/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RoundHomeoPlane
public import RemovableSingularityLean.FiniteGenus.RoundHomeoCharts
import Mathlib.Tactic.Linarith

/-!
# Rounding preserves the superlevel and its boundary up to homeomorphism

§3. Glue the planar deformation by the disjoint corner charts.
The superlevel is compact, so the resulting continuous bijection has
continuous inverse. Its effect on the two active faces is recorded
pointwise, including at the former corner points.
-/

public section

open Set Metric Filter Topology

namespace RemovableSingularityLean.FiniteGenus

open scoped Function

local notation "Pair" => ℝ × ℝ

section Glue

variable {ι : Type*} {V : ι → Set E3} {P : ι → Pair → E3} {m : E3 → Pair}
    {H : Pair ≃ₜ Pair} {S D : Set E3} {d r : ℝ} {x : E3}

private noncomputable def liftMargins (V : ι → Set E3) (P : ι → Pair → E3)
    (m : E3 → Pair) (H : Pair ≃ₜ Pair) (x : E3) : E3 := by
  classical
  exact if h : ∃ i, x ∈ V i then P h.choose (H (m x)) else x

private theorem lift_branch (hdis : Pairwise (Disjoint on V)) {i} (hx : x ∈ V i) :
    liftMargins V P m H x = P i (H (m x)) := by
  classical
  have he : ∃ j, x ∈ V j := ⟨i, hx⟩
  have hi : he.choose = i := by
    by_contra hn
    exact disjoint_left.mp (hdis hn) he.choose_spec hx
  rw [liftMargins, dite_eq_left he, hi]

private theorem lift_fixed
    (hl : ∀ i, ∀ x ∈ V i, x ∈ S → P i (m x) = x)
    (hx : x ∈ S) (he : H (m x) = m x) : liftMargins V P m H x = x := by
  classical
  rw [liftMargins, he]
  split
  · rename_i h
    exact hl _ _ h.choose_spec hx
  · rfl

private theorem lift_inverse
    (hdis : Pairwise (Disjoint on V)) (hcov : ∀ x ∈ D, ‖m x‖ < d → ∃ i, x ∈ V i)
    (hl : ∀ i, ∀ x ∈ V i, x ∈ S → P i (m x) = x)
    (hr : ∀ i, ∀ a ∈ ball (0 : Pair) d,
      ContinuousAt (P i) a ∧ P i a ∈ V i ∧ P i a ∈ S ∧ m (P i a) = a)
    (hx : x ∈ D) (hs : x ∈ S)
    (hsmall : H (m x) ≠ m x → ‖m x‖ < d ∧ ‖H (m x)‖ < d) :
    liftMargins V P m H x ∈ S ∧ m (liftMargins V P m H x) = H (m x) ∧
      liftMargins V P m H.symm (liftMargins V P m H x) = x := by
  by_cases he : H (m x) = m x
  · rw [lift_fixed hl hs he]
    exact ⟨hs, he.symm, lift_fixed hl hs ((H.symm_apply_eq).mpr he.symm)⟩
  obtain ⟨i, hi⟩ := hcov x hx (hsmall he).1
  obtain ⟨_, hv, hs', hm⟩ := hr i (H (m x)) (mem_ball_zero_iff.mpr (hsmall he).2)
  rw [lift_branch hdis hi, lift_branch hdis hv, hm, H.symm_apply_apply]
  exact ⟨hs', rfl, hl i x hi hs⟩

private theorem continuousOn_lift
    (hd : r < d) (hs : D ⊆ S) (hm : ContinuousOn m D)
    (ho : ∀ i, IsOpen (V i)) (hdis : Pairwise (Disjoint on V))
    (hcov : ∀ x ∈ D, ‖m x‖ < d → ∃ i, x ∈ V i)
    (hl : ∀ i, ∀ x ∈ V i, x ∈ S → P i (m x) = x)
    (hr : ∀ i, ∀ a ∈ ball (0 : Pair) d,
      ContinuousAt (P i) a ∧ P i a ∈ V i ∧ P i a ∈ S ∧ m (P i a) = a)
    (hsmall : ∀ x ∈ D, H (m x) ≠ m x → ‖m x‖ < r ∧ ‖H (m x)‖ < r) :
    ContinuousOn (liftMargins V P m H) D := by
  intro x hx
  by_cases h : ‖m x‖ < d
  · obtain ⟨i, hi⟩ := hcov x hx h
    have hh : ‖H (m x)‖ < d := by
      by_cases he : H (m x) = m x
      · rwa [he]
      · exact (hsmall x hx he).2.trans hd
    have hc := (hr i _ (mem_ball_zero_iff.mpr hh)).1
    have hc' : ContinuousWithinAt (P i ∘ H ∘ m) D x :=
      hc.comp_continuousWithinAt (f := H ∘ m) (x := x) (H.continuous.comp_continuousOn hm x hx)
    refine hc'.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((ho i).mem_nhds hi)] with y hy
    exact lift_branch hdis hy
  · have hh : r < ‖m x‖ := hd.trans_le (le_of_not_gt h)
    refine continuousWithinAt_id.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin, (hm x hx).norm.eventually (lt_mem_nhds hh)] with y hy hy'
    refine lift_fixed hl (hs hy) ?_
    by_contra hn
    exact (hsmall y hy hn).1.not_ge hy'.le

end Glue

variable {S : Set E3} {u : E3 → ℝ} {t R : ℝ}

private theorem min_zero_on_quadrant {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b = 0 ↔ a = 0 ∨ b = 0 := by
  rw [min_eq_iff]
  constructor
  · exact Or.imp And.left And.left
  · rintro (rfl | rfl)
    · exact .inl ⟨rfl, hb⟩
    · exact .inr ⟨rfl, ha⟩

/-- Rounding carries the two active faces onto the zero set of the rounded
cut. It fixes every point outside the small corner neighborhoods. -/
theorem exists_rounding_homeomorph
    (hs : embedded_surface S) (hp : (0 : E3) ∉ S) (ho : regular_radius S 0 R)
    (hu : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 u x)
    (ht : regular_height S 0 R u t) (hc : IsCompact (superlevel S 0 R u t)) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      ∃ e : (superlevel S 0 R u t) ≃ₜ ({x ∈ S | roundedCut u t R δ x ≤ 0} : Set E3),
        ∀ x : (superlevel S 0 R u t),
          (roundedCut u t R δ (e x).val = 0 ↔ dist x.val 0 = R ∨ u x.val = t) ∧
          (2 * δ ≤ ‖cutMargins u t R x.val‖ → (e x).val = x.val) := by
  obtain ⟨V, P, d, hd, hopen, hdis, hcov, hl, hr⟩ :=
    superlevel_corner_sections hs hp ho hu ht hc
  refine ⟨d / 3, by linarith, ?_⟩
  intro δ hδ hwidth
  have h2 : 2 * δ < d := by linarith
  obtain ⟨H, hH⟩ := exists_rounding_plane hδ
  let D := superlevel S 0 R u t
  let T := {x ∈ S | roundedCut u t R δ x ≤ 0}
  let m := cutMargins u t R
  let cost := fun p : Pair => max (δ - p.1) 0 ^ 2 + max (δ - p.2) 0 ^ 2
  have hcost (x : E3) : roundedCut u t R δ x = cost (m x) - δ ^ 2 := by
    unfold roundedCut
    rw [add_comm]
    rfl
  have hu' : ContinuousOn u D := fun x hx => (hu x hx.1).continuousAt.continuousWithinAt
  have hm : ContinuousOn m D :=
    (continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).prodMk
      (hu'.sub continuousOn_const)
  have hquad (x) (hx : x ∈ D) : 0 ≤ (m x).1 ∧ 0 ≤ (m x).2 :=
    ⟨sub_nonneg.mpr (mem_closedBall.mp hx.1.2), sub_nonneg.mpr hx.2⟩
  have hsmall (x) (hx : x ∈ D) := (hH (m x)).2.2.2 (hquad x hx)
  let F := liftMargins V P m H
  let G := liftMargins V P m H.symm
  have hf (x) (hx : x ∈ D) : F x ∈ S ∧ m (F x) = H (m x) ∧ G (F x) = x :=
    lift_inverse (H := H) hdis hcov hl hr hx hx.1.1 fun he =>
      ⟨(hsmall x hx he).1.trans h2, (hsmall x hx he).2.trans h2⟩
  have hft (x) (hx : x ∈ D) : F x ∈ T := by
    refine ⟨(hf x hx).1, ?_⟩
    rw [hcost, sub_nonpos, (hf x hx).2.1]
    exact (hH (m x)).2.1.mpr (hquad x hx)
  have hg (x) (hx : x ∈ T) : G x ∈ D ∧ F (G x) = x := by
    let p := H.symm (m x)
    have hpx : H p = m x := H.apply_symm_apply _
    have hq : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
      apply (hH p).2.1.mp
      change cost (H p) ≤ δ ^ 2
      rw [hpx]
      have h : roundedCut u t R δ x ≤ 0 := hx.2
      rwa [hcost, sub_nonpos] at h
    have hxD : x ∈ D := roundedCut_subset hδ hx
    obtain ⟨hs', hm', hinv⟩ := lift_inverse (H := H.symm) hdis hcov hl hr hxD hx.1 (by
      intro hne
      have hh := (hH p).2.2.2 hq (fun he => hne (he.symm.trans hpx))
      rw [hpx] at hh
      exact ⟨hh.2.trans h2, hh.1.trans h2⟩)
    change m (G x) = p at hm'
    rw [← hm'] at hq
    exact ⟨⟨⟨hs', mem_closedBall.mpr (sub_nonneg.mp hq.1)⟩, sub_nonneg.mp hq.2⟩, hinv⟩
  have hfcont : ContinuousOn F D :=
    continuousOn_lift h2 (fun _ hx => hx.1.1) hm hopen hdis hcov hl hr hsmall
  let e : D ≃ T :=
    { toFun := fun x => ⟨F x.val, hft _ x.property⟩
      invFun := fun y => ⟨G y.val, (hg _ y.property).1⟩
      left_inv := fun x => Subtype.ext (hf _ x.property).2.2
      right_inv := fun y => Subtype.ext (hg _ y.property).2 }
  have : CompactSpace D := isCompact_iff_compactSpace.mp hc
  have he : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.mp hfcont).subtype_mk (fun x => hft _ x.property)
  refine ⟨he.homeoOfEquivCompactToT2, ?_⟩
  intro x
  constructor
  · change roundedCut u t R δ (F x.val) = 0 ↔ _
    rw [hcost, sub_eq_zero, (hf _ x.property).2.1]
    refine (hH (m x.val)).2.2.1.trans ?_
    obtain ⟨ha, hb⟩ := hquad _ x.property
    rw [min_zero_on_quadrant ha hb]
    exact or_congr (sub_eq_zero.trans eq_comm) sub_eq_zero
  · intro hfar
    exact lift_fixed (H := H) hl x.property.1.1 (by
      by_contra hn
      exact (hsmall _ x.property hn).1.not_ge hfar)

end RemovableSingularityLean.FiniteGenus
