/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideDisks
public import RemovableSingularityLean.RemovalCriteria.WhiteLift
import RemovableSingularityLean.LocalGeometry.LogGapTangential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The center comparison disk in planar coordinates

Restrict the center graph to an orthonormal frame of the horizontal plane.
Its two derivatives and the graph equation then have the form required
by the interior estimate.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem disk_hessian_frame {f : E3 → ℝ} {i : Plane →ₗᵢ[ℝ] E3}
    {y : Plane} (hc : ContDiffAt ℝ 2 f (i y)) (b c : Plane) :
    fderiv ℝ (fderiv ℝ (f ∘ i)) y b c = fderiv ℝ (fderiv ℝ f) (i y) (i b) (i c) := by
  let j := i.toContinuousLinearMap
  let T := (ContinuousLinearMap.compL ℝ Plane E3 ℝ).flip j
  change ContDiffAt ℝ 2 f (j y) at hc
  have he : fderiv ℝ (f ∘ i) =ᶠ[𝓝 y] T ∘ (fderiv ℝ f ∘ j) := by
    filter_upwards [j.continuous.continuousAt.eventually (hc.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z j.hasFDerivAt).fderiv
  have hf := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [he.fderiv_eq, (T.hasFDerivAt.comp y (hf.hasFDerivAt.comp y j.hasFDerivAt)).fderiv]
  rfl

/-- The actual center disk supplies the planar data for the interior modulus. -/
theorem white_disk_equation {F : E3 → E3 → ℝ} {n : E3} {v : ℝ → E3 → ℝ}
    {h d : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
    (hn : ‖n‖ = 1) (hi : ∀ y, ⟪n, i y⟫ = 0) (hd : d ≤ 1)
    (hv : comparisonDisks (fun y => F (h • y)) n v d) :
    let u := v 0 ∘ i
    let L := i.toContinuousLinearMap.adjoint
    let g := fun y => i y + u y • n
    let H := fun z : E3 => ⟪n, z⟫ - u (L z)
    (∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w) ∧
    ∀ y ∈ ball (0 : Plane) (1 / 16),
      ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 ∧ ‖g y‖ ≤ 1 ∧
      (∀ b c : Plane, ‖b‖ = 1 → ‖c‖ = 1 → |fderiv ℝ (fderiv ℝ u) y b c| ≤ 54) ∧
      graphEquationAt (fun z w => F (0 + h • z) w) H n (g y) := by
  intro u L g H
  have hr (w : E3) : ⟪n, w⟫ = 0 ↔ ∃ z, i z = w := by
    change ⟪n, w⟫ = 0 ↔ w ∈ i.toContinuousLinearMap.range
    rw [LocalGeometry.gap_frame_range hn hi, Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hH : H = graphHeight n (v 0) := by
    funext z
    unfold H u L graphHeight
    rw [Function.comp_apply, white_projection_split hn hr]
  refine ⟨hr, ?_⟩
  intro y hy
  have hy' : ‖i y‖ < 1 / 16 := by rw [i.norm_map]; exact mem_ball_zero_iff.mp hy
  have hy₁ : ‖i y‖ < 1 := hy'.trans (by norm_num)
  obtain ⟨hc, h₁, h₂, he⟩ := hv.2.2.2 0 (by constructor <;> norm_num) _ (hi y) hy₁
  refine ⟨hc.comp y i.toContinuousLinearMap.contDiff.contDiffAt, ?_, ?_, ?_, ?_⟩
  · have hf := (hc.differentiableAt (by norm_num)).hasFDerivAt
    have hu : fderiv ℝ u y = (fderiv ℝ (v 0) (i y)).comp i.toContinuousLinearMap :=
      (hf.comp y i.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [hu]
    refine ((fderiv ℝ (v 0) (i y)).opNorm_comp_le _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) i.norm_toContinuousLinearMap_le).trans
      (h₁.trans (by norm_num))
  · have hh := hv.2.1 0 (by constructor <;> norm_num) _ (hi y) hy₁.le
    rw [sub_zero] at hh
    refine (norm_add_le (i y) (v 0 (i y) • n)).trans ?_
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
    linarith only [hy', hh]
  · intro b c hb hc'
    rw [disk_hessian_frame hc, ← Real.norm_eq_abs]
    have hbc := (fderiv ℝ (fderiv ℝ (v 0)) (i y) (i b)).le_of_opNorm_le
      ((fderiv ℝ (fderiv ℝ (v 0)) (i y)).le_of_opNorm_le (h₂.trans hd) (i b)) (i c)
    rw [i.norm_map, i.norm_map, hb, hc', mul_one, mul_one] at hbc
    exact hbc.trans (by norm_num)
  · simp only [zero_add, hH]
    exact he

end RemovableSingularityLean.RemovalCriteria
