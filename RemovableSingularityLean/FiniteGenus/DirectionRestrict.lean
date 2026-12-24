/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonOperator
public import RemovableSingularityLean.RemovalCriteria.SlideDisks
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Restricting direction disks to a common frame

§3. To compare disks constructed in different
local frames, express both in any one frame of the same plane. The
orthogonal projection in the defining function recovers the planar
equation, and the isometry preserves the derivative bounds.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Metric Set InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : E3) 1

private theorem direction_restrict_bounds {i : Plane →ₗᵢ[ℝ] E3}
    {v : E3 → ℝ} {a : Plane} (hc : ContDiffAt ℝ 2 v (i a)) :
    let u := fun y => v (i y)
    ContDiffAt ℝ 2 u a ∧ ‖gradient u a‖ ≤ ‖fderiv ℝ v (i a)‖ ∧
      ‖fderiv ℝ (fderiv ℝ u) a‖ ≤ ‖fderiv ℝ (fderiv ℝ v) (i a)‖ := by
  intro u
  let L := i.toContinuousLinearMap
  let T := (ContinuousLinearMap.compL ℝ Plane E3 ℝ).flip L
  have hL : ‖L‖ ≤ 1 := i.norm_toContinuousLinearMap_le
  have hT : ‖T‖ ≤ 1 := by
    refine T.opNorm_le_bound zero_le_one fun M => ?_
    rw [one_mul]
    exact (M.opNorm_comp_le L).trans (mul_le_of_le_one_right (norm_nonneg M) hL)
  have hd : fderiv ℝ u =ᶠ[𝓝 a] T ∘ (fderiv ℝ v ∘ L) := by
    filter_upwards [L.continuous.continuousAt.eventually (hc.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  refine ⟨hc.comp a L.contDiff.contDiffAt, ?_, ?_⟩
  · rw [← (toDual ℝ Plane).norm_map (gradient u a), toDual_gradient, hd.eq_of_nhds,
      Function.comp_apply, Function.comp_apply]
    exact (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
  · have hv : DifferentiableAt ℝ (fderiv ℝ v) (L a) :=
      (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hf := T.hasFDerivAt.comp a (hv.hasFDerivAt.comp a L.hasFDerivAt)
    rw [hd.fderiv_eq, hf.fderiv]
    refine (T.opNorm_comp_le _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg ((fderiv ℝ (fderiv ℝ v) (i a)).comp L)) hT).trans ?_
    exact ((fderiv ℝ (fderiv ℝ v) (i a)).opNorm_comp_le L).trans
      (mul_le_of_le_one_right (norm_nonneg _) hL)

/-- Every comparison disk solves the same planar equation in any
orthonormal frame of the plane perpendicular to its axis. -/
theorem direction_restrict {F : E3 → E3 → ℝ} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {h d s : ℝ} {v : ℝ → E3 → ℝ}
    (hh : ∀ y ∈ B, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : |h| ≤ 1 / 8) (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hv : comparisonDisks (fun x => F (h • x)) n v d) (ht : s ∈ Ioo (-1 : ℝ) 1) :
    let u := fun y => v s (i y)
    let L := i.toContinuousLinearMap
    ContinuousOn u (closedBall (0 : Plane) 1) ∧ ∀ y : Plane, ‖y‖ < 1 →
      ContDiffAt ℝ 2 u y ∧ |u y| ≤ 2 ∧ ‖gradient u y‖ ≤ 1 ∧
      ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ d ∧
      (∑ j, ∑ k, comparisonA F h n L y (u y) (gradient u y) j k *
        fderiv ℝ (fderiv ℝ u) y (e j) (e k)) = comparisonB F h n L y (u y) (gradient u y) := by
  intro u L
  have ho (y) : ⟪n, i y⟫ = 0 := (hi _).mpr ⟨y, rfl⟩
  have ht' := Ioo_subset_Icc_self ht
  constructor
  · refine hv.1.comp (f := fun y => (s, i y))
      (continuous_const.prodMk i.continuous).continuousOn ?_
    intro y hy
    exact ⟨ht', ho y, (i.norm_map y).le.trans (mem_closedBall_zero_iff.mp hy)⟩
  intro y hy
  have hy' := (i.norm_map y).trans_lt hy
  obtain ⟨hc, hd, hd₂, he⟩ := hv.2.2.2 s ht (i y) (ho y) hy'
  obtain ⟨hcu, hu₁, hu₂⟩ := direction_restrict_bounds (i := i) hc
  have hu : |u y| ≤ 2 := by
    have hb : |u y - s| ≤ 1 / 4 := hv.2.1 s ht' (i y) (ho y) hy'.le
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hb).1, (abs_le.mp hb).2,
      ht.1, ht.2])
  refine ⟨hcu, hu, hu₁.trans hd, hu₂.trans hd₂, ?_⟩
  have hpos : h • (i y + u y • n) ∈ B := by
    have hb := norm_add_le (i y) (u y • n)
    rw [norm_smul, hn, Real.norm_eq_abs, mul_one] at hb
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (show ‖i y + u y • n‖ ≤ 3 by linarith only [hb, hu, hy'])
      (abs_nonneg h)).trans_lt (by linarith only [hs])
  have hheight : RemovalCriteria.graphHeight n (v s) = fun z => ⟪n, z⟫ - u (L.adjoint z) := by
    funext z
    unfold RemovalCriteria.graphHeight
    rw [← white_projection_split hn hi z]
  rw [hheight] at he
  exact (comparison_planar_iff hn hi hcu hh hF hpos).mp he

end RemovableSingularityLean.FiniteGenus
