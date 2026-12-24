/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.Superlevel
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# An explicit smoothing of the two faces of a height cut

§3. Replace the corner of the nonnegative quadrant by a quarter
circle in the height and radial constraints. The function is C¹ at
both joins and its differential is a nonnegative combination of the
outward differentials. No second derivative of the height is needed.
-/

public section

open Set Metric Filter Topology

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {u : E3 → ℝ} {x : E3} {t R δ : ℝ}

private theorem derivative_sq_posPart (a : ℝ) :
    HasDerivAt (fun x : ℝ => max x 0 ^ 2) (2 * max a 0) a := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    simp [max_eq_right hx.le]
  · subst a
    rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hc : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
    have hh := hc.continuousWithinAt (x := 0) (s := {0}ᶜ)
    simp only [max_self, ContinuousWithinAt] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x ≠ 0 := hx
    rw [slope_def_field]
    rcases hne.lt_or_gt with h | h
    · simp [max_eq_right h.le]
    · simp [max_eq_left h.le, sq, mul_div_cancel_right₀ _ hne]
  · rw [max_eq_left h.le]
    have hd : HasDerivAt (fun x : ℝ => x ^ 2) (2 * a) a := by
      simpa using (hasDerivAt_id' a).fun_pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx
    rw [max_eq_left hx.le]

private theorem smooth_sq_posPart :
    ContDiff ℝ 1 (fun x : ℝ => max x 0 ^ 2) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (derivative_sq_posPart x).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ => max x 0 ^ 2) = fun x => 2 * max x 0 from
    funext fun x => (derivative_sq_posPart x).deriv]
  exact continuous_const.mul (continuous_id.max continuous_const)

/-- Take the nonpositive sublevel. The size δ is measured separately
in height and radius. -/
@[expose] noncomputable def roundedCut (u : E3 → ℝ) (t R δ : ℝ) (x : E3) : ℝ :=
  max (δ - (u x - t)) 0 ^ 2 + max (δ - (R - dist x 0)) 0 ^ 2 - δ ^ 2

theorem roundedCut_contDiffAt (hu : ContDiffAt ℝ 1 u x) (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (roundedCut u t R δ) x := by
  have hr : ContDiffAt ℝ 1 (fun y : E3 => dist y 0) x :=
    contDiffAt_id.dist ℝ contDiffAt_const hx
  exact ((smooth_sq_posPart.contDiffAt.comp x (contDiffAt_const.sub (hu.sub contDiffAt_const))).add
    (smooth_sq_posPart.contDiffAt.comp x (contDiffAt_const.sub (contDiffAt_const.sub hr)))).sub contDiffAt_const

theorem roundedCut_derivative (hu : DifferentiableAt ℝ u x) (hx : x ≠ 0) :
    let a := 2 * max (δ - (u x - t)) 0
    let b := 2 * max (δ - (R - dist x 0)) 0
    HasFDerivAt (roundedCut u t R δ)
      (a • (-fderiv ℝ u x) + b • fderiv ℝ (fun y : E3 => dist y 0) x) x := by
  have hr : DifferentiableAt ℝ (fun y : E3 => dist y 0) x :=
    differentiableAt_id.dist ℝ (differentiableAt_const _) hx
  have hm := (hr.hasFDerivAt.const_sub R).const_sub δ
  rw [neg_neg] at hm
  exact (((derivative_sq_posPart _).comp_hasFDerivAt x
    ((hu.hasFDerivAt.sub_const t).const_sub δ)).add
    ((derivative_sq_posPart _).comp_hasFDerivAt x hm)).sub_const (δ ^ 2)

private theorem rounded_margins {a b : ℝ} (hδ : 0 < δ)
    (h : max (δ - a) 0 ^ 2 + max (δ - b) 0 ^ 2 ≤ δ ^ 2) :
    0 ≤ a ∧ 0 ≤ b := by
  constructor
  · have hh : max (δ - a) 0 ≤ δ := le_of_sq_le_sq
      (le_trans (le_add_of_nonneg_right (sq_nonneg _)) h) hδ.le
    linarith only [(le_max_left (δ - a) 0).trans hh]
  · have hh : max (δ - b) 0 ≤ δ := le_of_sq_le_sq
      (le_trans (le_add_of_nonneg_left (sq_nonneg _)) h) hδ.le
    linarith only [(le_max_left (δ - b) 0).trans hh]

theorem roundedCut_subset (hδ : 0 < δ) :
    {x ∈ S | roundedCut u t R δ x ≤ 0} ⊆ superlevel S 0 R u t := by
  rintro x ⟨hx, h⟩
  obtain ⟨ha, hb⟩ := rounded_margins hδ (sub_nonpos.mp h)
  exact ⟨⟨hx, mem_closedBall.mpr (sub_nonneg.mp hb)⟩, sub_nonneg.mp ha⟩

private theorem edge_zero_iff {a : ℝ} (hδ : 0 < δ) :
    max (δ - a) 0 ^ 2 = δ ^ 2 ↔ a = 0 := by
  constructor
  · intro h
    have hh := (sq_eq_sq₀ (le_max_right (δ - a) 0) hδ.le).mp h
    have hp : 0 < max (δ - a) 0 := hh.symm ▸ hδ
    rw [max_eq_left (le_of_lt (by simpa using hp : 0 < δ - a))] at hh
    linarith
  · rintro rfl
    rw [sub_zero, max_eq_left hδ.le]

theorem roundedCut_on_level_side (hδ : 0 < δ) (hd : δ ≤ R - dist x 0) :
    roundedCut u t R δ x = 0 ↔ u x = t := by
  rw [roundedCut, sub_eq_zero, max_eq_right (sub_nonpos.mpr hd), zero_pow (by decide : 2 ≠ 0),
    add_zero, edge_zero_iff hδ, sub_eq_zero]

theorem roundedCut_on_rim_side (hδ : 0 < δ) (hu : δ ≤ u x - t) :
    roundedCut u t R δ x = 0 ↔ dist x 0 = R := by
  rw [roundedCut, sub_eq_zero, max_eq_right (sub_nonpos.mpr hu), zero_pow (by decide : 2 ≠ 0),
    zero_add, edge_zero_iff hδ, sub_eq_zero, eq_comm]

/-- Every interior point outside the two small strips is strictly
inside the rounded surface. -/
theorem roundedCut_strict (hδ : 0 < δ) (hu : δ ≤ u x - t) (hd : δ ≤ R - dist x 0) :
    roundedCut u t R δ x < 0 := by
  rw [roundedCut, max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hd),
    zero_pow (by decide : 2 ≠ 0), zero_add, zero_sub, neg_lt_zero]
  exact sq_pos_of_pos hδ

private theorem sq_posPart_le {a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) :
    max (δ - a) 0 ^ 2 ≤ δ ^ 2 :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ ha) hδ.le) 2

/-- Only the square of side δ at the corner is changed. -/
theorem roundedCut_unchanged (hδ : 0 < δ) (hx : x ∈ superlevel S 0 R u t)
    (h : δ ≤ u x - t ∨ δ ≤ R - dist x 0) : roundedCut u t R δ x ≤ 0 := by
  rw [roundedCut, sub_nonpos]
  rcases h with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0), zero_add]
    exact sq_posPart_le hδ (sub_nonneg.mpr (mem_closedBall.mp hx.1.2))
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0), add_zero]
    exact sq_posPart_le hδ (sub_nonneg.mpr hx.2)

theorem compact_roundedCut (hδ : 0 < δ) (h0 : (0 : E3) ∉ S)
    (hc : IsCompact (superlevel S 0 R u t))
    (hu : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 u x) :
    IsCompact {x ∈ S | roundedCut u t R δ x ≤ 0} := by
  have hh : ContinuousOn (roundedCut u t R δ) (superlevel S 0 R u t) := by
    intro x hx
    have hx' : x ≠ 0 := fun h => h0 (h ▸ hx.1.1)
    exact (roundedCut_contDiffAt (hu x hx.1) hx').continuousAt.continuousWithinAt
  have he : {x ∈ S | roundedCut u t R δ x ≤ 0} =
      {x ∈ superlevel S 0 R u t | roundedCut u t R δ x ≤ 0} := by
    ext x
    exact ⟨fun hx => ⟨roundedCut_subset hδ hx, hx.2⟩, fun hx => ⟨hx.1.1.1, hx.2⟩⟩
  rw [he]
  exact hc.of_isClosed_subset (hh.preimage_isClosed_of_isClosed hc.isClosed
    (isClosed_Iic (a := 0))) (fun _ hx => hx.1)

/-- A common width exists for all corners by compactness, including
the case when there are no corners at all. -/
theorem corner_strip {P : E3 → Prop} (hc : IsCompact (superlevel S 0 R u t))
    (hu : ContinuousOn u (superlevel S 0 R u t))
    (h : ∀ x ∈ S, dist x 0 = R → u x = t → ∀ᶠ y in 𝓝[S] x, P y) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ superlevel S 0 R u t,
      u x - t ≤ d → R - dist x 0 ≤ d → P x := by
  let V := interior {x | x ∈ S → P x}
  have hv : ∀ x ∈ S, dist x 0 = R → u x = t → x ∈ V := by
    intro x hx hr ht
    exact mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp (h x hx hr ht))
  let D := superlevel S 0 R u t
  let f := fun x => (u x - t) + (R - dist x 0)
  have hc' : IsCompact (D \ V) := hc.diff isOpen_interior
  have hf : ContinuousOn f D :=
    (hu.sub continuousOn_const).add
      (continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn)
  by_cases hn : (D \ V).Nonempty
  · obtain ⟨x, hx, hx'⟩ := hc'.exists_isMinOn hn (hf.mono sdiff_subset)
    have h₁ : 0 ≤ u x - t := sub_nonneg.mpr hx.1.2
    have h₂ : 0 ≤ R - dist x 0 := sub_nonneg.mpr (mem_closedBall.mp hx.1.1.2)
    have hp : 0 < f x := by
      by_contra! hle
      unfold f at hle
      exact hx.2 (hv x hx.1.1.1 (by linarith) (by linarith))
    refine ⟨f x / 3, by linarith, fun y hy h₃ h₄ => ?_⟩
    by_cases hyv : y ∈ V
    · exact interior_subset hyv hy.1.1
    have hh : f x ≤ f y := hx' (show y ∈ D \ V from ⟨hy, hyv⟩)
    change f x ≤ (u y - t) + (R - dist y 0) at hh
    linarith
  · refine ⟨1, one_pos, fun x hx _ _ => ?_⟩
    have hxv : x ∈ V := Classical.byContradiction fun hh => hn ⟨x, hx, hh⟩
    exact interior_subset hxv hx.1.1

end RemovableSingularityLean.FiniteGenus
