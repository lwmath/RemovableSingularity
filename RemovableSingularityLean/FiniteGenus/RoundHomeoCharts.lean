/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RoundCut
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Linarith

/-!
# Uniform surface charts at the corners

§3. Use the two margins as actual coordinates near every corner.
The chart neighborhoods are disjoint, and the same small box in the
margin plane works for all inverse charts.
-/

public section

open Set Metric Filter Topology

namespace RemovableSingularityLean.FiniteGenus

open scoped Function

local notation "Pair" => ℝ × ℝ

variable {S : Set E3} {u : E3 → ℝ} {t R : ℝ}

local notation "D" => superlevel S 0 R u t
local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)

/-- Coordinates ordered as in the superlevel transversality theorem. -/
@[expose] noncomputable def cutMargins (u : E3 → ℝ) (t R : ℝ) (x : E3) : Pair :=
  (R - dist x 0, u x - t)

local notation "M" => cutMargins u t R
local notation "C" => (D ⊓ M ⁻¹' ({0} : Set Pair) : Set E3)

private theorem local_section
    (hs : embedded_surface S) (hp : (0 : E3) ∉ S) (ho : regular_radius S 0 R)
    (hu : ∀ x ∈ W, ContDiffAt ℝ 1 u x) (ht : regular_height S 0 R u t)
    {x : E3} (hx : x ∈ C) :
    ∃ (P : Pair → E3) (r : ℝ), 0 < r ∧
      (∀ y ∈ ball x (2 * r), y ∈ S → P (M y) = y) ∧
      ∀ᶠ a in 𝓝 0, ContinuousAt P a ∧ P a ∈ ball x r ∧ P a ∈ S ∧ M (P a) = a := by
  obtain ⟨f, L, A, B, hf, _, hS, hA, hB, _, _, hsur⟩ :=
    superlevel_transversality hs hp ho hu ht x hx.1.1
  have hx0 : M x = 0 := hx.2
  have hfx : f x = 0 := hS.self_of_nhds.mp hx.1.1.1
  have hr := hsur (congrArg Prod.fst hx0) (congrArg Prod.snd hx0)
  let T := (L.prod (A.prod B)).toLinearMap
  have hdim : Module.finrank ℝ E3 = Module.finrank ℝ (ℝ × Pair) := by
    simp [E3, Module.finrank_prod]
  have hb : Function.Bijective T :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) hdim).mpr hr, hr⟩
  let e := (LinearEquiv.ofBijective T hb).toContinuousLinearEquiv
  let F := fun y => (f y, M y)
  have he : HasStrictFDerivAt F (e : E3 →L[ℝ] ℝ × Pair) x := hf.prodMk (hA.prodMk hB)
  let H := HasStrictFDerivAt.toOpenPartialHomeomorph F he
  have hxH : x ∈ H.source := he.mem_toOpenPartialHomeomorph_source
  let P := fun a : Pair => H.symm (0, a)
  have h0 : H x = (0, (0 : Pair)) := Prod.ext hfx hx0
  have hP0 : P 0 = x := by unfold P; rw [← h0, H.left_inv hxH]
  have htar : (0, (0 : Pair)) ∈ H.target := h0 ▸ H.map_source hxH
  have hi : Continuous (fun a : Pair => ((0 : ℝ), a)) := continuous_const.prodMk continuous_id
  have hc : ContinuousAt P 0 := (H.continuousAt_symm htar).comp (x := 0) hi.continuousAt
  have hl : Tendsto P (𝓝 0) (𝓝 x) := hP0 ▸ hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (H.open_source.mem_nhds hxH) hS)
  refine ⟨P, r / 2, half_pos hr, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    intro y hy hyS
    have hh : H y = (0, M y) := Prod.ext ((hball hy).2.mp hyS) rfl
    unfold P
    rw [← hh, H.left_inv (hball hy).1]
  · filter_upwards [hi.continuousAt.eventually (H.open_target.mem_nhds htar),
      hl.eventually (ball_mem_nhds _ (half_pos hr)), hl.eventually hS] with a ha ha' hs'
    have hright : (f (P a), M (P a)) = (0, a) := H.right_inv ha
    exact ⟨(H.continuousAt_symm ha).comp (x := a) hi.continuousAt, ha', hs'.mpr (congrArg Prod.fst hright),
      congrArg Prod.snd hright⟩

/-- A common radius in the plane of the margins, with disjoint inverse
branches and coverage of the entire small strip in the superlevel. -/
theorem superlevel_corner_sections
    (hs : embedded_surface S) (hp : (0 : E3) ∉ S) (ho : regular_radius S 0 R)
    (hu : ∀ x ∈ W, ContDiffAt ℝ 1 u x) (ht : regular_height S 0 R u t)
    (hc : IsCompact D) :
    ∃ (V : C → Set E3) (P : C → Pair → E3) (d : ℝ), 0 < d ∧
      (∀ i, IsOpen (V i)) ∧ Pairwise (Disjoint on V) ∧
      (∀ x ∈ D, ‖M x‖ < d → ∃ i, x ∈ V i) ∧
      (∀ i, ∀ x ∈ V i, x ∈ S → P i (M x) = x) ∧
      ∀ i, ∀ a ∈ ball (0 : Pair) d,
        ContinuousAt (P i) a ∧ P i a ∈ V i ∧ P i a ∈ S ∧ M (P i a) = a := by
  classical
  have hu' : ContinuousOn u D := fun x hx => (hu x hx.1).continuousAt.continuousWithinAt
  have hm : ContinuousOn M D :=
    (continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).prodMk
      (hu'.sub continuousOn_const)
  have hc' : IsCompact C := hc.of_isClosed_subset
    (hm.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton) inter_subset_left
  choose P r hr hleft hright using fun x : C => local_section hs hp ho hu ht x.property
  let V := fun x : C => ball x.val (r x)
  have hxV (x : C) : x.val ∈ V x := mem_ball_self (hr x)
  have hopen (x : C) : IsOpen (V x) := isOpen_ball
  have hsep (x y : C) (hne : x ≠ y) : 2 * r x ≤ dist y.val x.val := by
    by_contra! h
    have hx0 : M x = 0 := x.property.2
    have hy0 : M y = 0 := y.property.2
    have hx' := hleft x x (mem_ball_self (mul_pos two_pos (hr x))) x.property.1.1.1
    have hy' := hleft x y (mem_ball.mpr h) y.property.1.1.1
    rw [hx0] at hx'
    rw [hy0] at hy'
    exact hne (Subtype.ext (hx'.symm.trans hy'))
  have hdis : Pairwise (Disjoint on V) := by
    intro x y hne
    refine ball_disjoint_ball ?_
    have h₁ := hsep x y hne
    rw [dist_comm] at h₁
    linarith only [h₁, hsep y x (Ne.symm hne)]
  obtain ⟨I, hI⟩ := hc'.elim_finite_subcover V hopen
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  have hfin : (C).Finite := by
    refine (I.finite_toSet.image Subtype.val).subset ?_
    intro x hx
    let y : C := ⟨x, hx⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hx)
    have heq : i = y := by
      by_contra hn
      exact disjoint_left.mp (hdis hn) hxi (hxV y)
    exact ⟨i, hi, congrArg Subtype.val heq⟩
  let : Finite C := hfin.to_subtype
  obtain ⟨a, ha, hstrip⟩ := corner_strip hc hu' (P := fun y => ∃ i, y ∈ V i) (by
    intro x hx hR ht'
    have h : x ∈ C := by
      exact ⟨⟨⟨hx, mem_closedBall.mpr hR.le⟩, ht'.ge⟩,
        show M x = 0 from Prod.ext (sub_eq_zero.mpr hR.symm) (sub_eq_zero.mpr ht')⟩
    exact (eventually_nhdsWithin_of_eventually_nhds ((hopen ⟨x, h⟩).mem_nhds (hxV ⟨x, h⟩))).mono
      fun _ hy => ⟨⟨x, h⟩, hy⟩)
  have hall := eventually_all.mpr hright
  obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨V, P, min a b, lt_min ha hb, hopen, hdis, ?_,
    fun i x hx hxS => hleft i x (ball_subset_ball (by linarith [hr i]) hx) hxS,
    fun i z hz => hball (ball_subset_ball (min_le_right _ _) hz) i⟩
  intro x hx hm'
  have hnorm := lt_of_lt_of_le hm' (min_le_left _ _)
  rw [cutMargins, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hnorm
  exact hstrip x hx ((le_abs_self _).trans hnorm.2.le) ((le_abs_self _).trans hnorm.1.le)

end RemovableSingularityLean.FiniteGenus
