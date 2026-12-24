/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentDisk
public import RemovableSingularityLean.Foundations.Integrand
import RemovableSingularityLean.LocalGeometry.SVArea
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Pulling a surface test back to a tangent disk

§5. The graph derivative has norm at most two on
the disk. At points of differentiability of the pullback the local
inverse recovers a relative differential on the surface, and only
its tangent part contributes to the chart derivative.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory Filter Topology LocalGeometry
open scoped NNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

theorem flux_disk_gradient {S : Set E3} {p n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {R H : ℝ} {f : E3 → ℝ} {L : ℝ≥0}
    (hs : embedded_surface S) (h : IsTangentGraphDisk S p i n u R H)
    (hl : LipschitzOnWith L f S) :
    let X := tangentGraph p i n u
    LipschitzOnWith 2 X (ball 0 R) ∧
      ∀ᵐ y ∂(surfaceMeasure Plane).restrict (ball 0 R),
        ‖D (f ∘ X) y‖ ≤ 2 * ‖gapBaseGradient S f (X y)‖ := by
  intro X
  obtain ⟨_, _, _, _, hu, _, _, P, _, _, hp, _⟩ := h
  let B := ball (0 : Plane) R
  have hm : MapsTo X B S := fun y hy => (hp y hy).1
  have hX (y) (hy : y ∈ B) : DifferentiableAt ℝ X y :=
    differentiableAt_tangentGraph p i n
      ((hu.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by decide))
  have hb (y) (hy : y ∈ B) : ‖D X y‖ ≤ 2 :=
    (hp y hy).2.2.1.trans (by norm_num)
  have hL : LipschitzOnWith 2 X B := by
    refine (convex_ball _ _).lipschitzOnWith_of_nnNorm_fderiv_le hX fun y hy => ?_
    exact_mod_cast hb y hy
  refine ⟨hL, ?_⟩
  let _ : (surfaceMeasure Plane).IsAddHaarMeasure := sv_plane_haar
  have hd := (hl.comp hL hm).ae_differentiableWithinAt (μ := surfaceMeasure Plane)
    measurableSet_ball
  filter_upwards [ae_restrict_mem measurableSet_ball, hd] with y hy hy'
  have hx : X y ∈ S := hm hy
  have hn : B ∈ 𝓝 y := isOpen_ball.mem_nhds hy
  have hf : DifferentiableWithinAt ℝ f S (X y) := by
    let G := fun z => P z - P p
    have hg : G (X y) = y := (hp y hy).2.1
    have hi : ∀ᶠ z in 𝓝[S] (X y), X (G z) = z := by
      filter_upwards [(hp y hy).2.2.2.1] with z hz
      obtain ⟨a, ha, rfl⟩ := hz
      exact congrArg X (hp a ha).2.1
    have hy'' : DifferentiableAt ℝ (f ∘ X) (G (X y)) := by
      rw [hg]
      exact hy'.differentiableAt hn
    have hG : DifferentiableAt ℝ G (X y) := P.differentiableAt.sub_const _
    exact (hy''.comp (X y) hG).differentiableWithinAt.congr_of_eventuallyEq_of_mem
      (hi.mono fun _ hz => (congrArg f hz).symm) hx
  have hc := (hf.hasFDerivWithinAt.comp y
    (hX y hy).hasFDerivAt.hasFDerivWithinAt hm).hasFDerivAt hn
  obtain ⟨g, hg, he⟩ := exists_tangent_equation hs hx
  have hu' := (gap_local_normal_eventually hg).self_of_nhds.2.1
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv := tangent_normal_deriv_zero hg (hX y hy) (eventually_of_mem hn fun _ ha => hm ha) v
  have hid : ⟪gapBaseGradient S f (X y), D X y v⟫ = D (f ∘ X) y v := by
    rw [gapBaseGradient, gapTangentialGradient, he, NormedSpace.normalize, hu',
      inv_one, one_smul, inner_sub_left, real_inner_smul_left, hv, mul_zero, sub_zero,
      inner_gradientWithin_left, hc.fderiv, ContinuousLinearMap.comp_apply]
  rw [← hid, Real.norm_eq_abs, mul_comm 2, mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((D X y).le_of_opNorm_le (hb y hy) v) (norm_nonneg _))

end RemovableSingularityLean.IntrinsicFlux
