/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartConnectionField
public import RemovableSingularityLean.LocalGeometry.AVHorizontalDet
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
import Mathlib.Tactic.Ring

/-!
# Derivative of the volume factor

§2. Metric compatibility expresses the first derivative
of the chart metric as an infinitesimal congruence. Its determinant
therefore gives the trace of the connection after taking a square root.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Filter Set Topology RemovalCriteria
open scoped Bundle ContDiff Manifold RealInnerProductSpace

local notation "End₃" => E3 →L[ℝ] E3

open CovariantDerivative

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "T" => TangentSpace I₃

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => T x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → T x → ℝ} {y z : E3}
  (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)

include he hs

theorem av_chart_trace (hy : y ∈ e.target) (u : E3) (L : End₃)
    (A : T (e.symm y) →L[ℝ] T (e.symm y))
    (ha : ∀ v, A (chartLift e y v) = chartLift e y (L v + chartConnection e y u v)) :
    LinearMap.trace ℝ _ A.toLinearMap =
      LinearMap.trace ℝ E3 L.toLinearMap +
      LinearMap.trace ℝ E3 (chartConnection e y u).toLinearMap := by
  let B := LinearEquiv.ofBijective (chartLift e y).toLinearMap (chartLift_bijective he hs hy)
  have h : A.toLinearMap =
      B.conj (L.toLinearMap + (chartConnection e y u).toLinearMap) := by
    ext1 v
    obtain ⟨w,rfl⟩ := B.surjective v
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact ha w
  rw [h, LinearMap.trace_conj', map_add]

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]

private theorem av_metric_rate (hy : y ∈ e.target) (u : E3) :
    fderiv ℝ (chartMetric e) y u =
      (chartConnection e y u).adjoint ∘L chartMetric e y +
      chartMetric e y ∘L chartConnection e y u := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  ext1 v
  apply ext_inner_right ℝ
  intro w
  have hd (a : E3) := mdifferentiableAt_chartField he hs hy (differentiableAt_const a)
  have hc := isMetricCompatible_leviCivitaConnection I₃ (M := N)
  have h := hc.mvfderiv_inner_eq (chartField e (fun _ => u)) (hd v) (hd w)
  dsimp only at h
  simp only [chartField_apply he hs hy, leviCivita_chartField_const he hs hy] at h
  rw [mvfderiv_inner_chartField he hs hy (differentiableAt_const v)] at h
  simp at h
  rw [h, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    inner_chartMetric, inner_chartMetric, add_comm]

theorem av_chart_weight (hy : y ∈ e.target) (u : E3) :
    fderiv ℝ (chartWeight e) y u =
      chartWeight e y * LinearMap.trace ℝ E3 (chartConnection e y u).toLinearMap := by
  have hm := (contDiffAt_chartMetric hs hy).differentiableAt (by decide)
  have hw := (contDiffAt_chartWeight he hs hy).differentiableAt (by decide)
  have hd := (av_det_differentiable _).hasFDerivAt.comp y hm.hasFDerivAt
  have hw' := hw.hasFDerivAt.pow 2
  have heq : (fun x => chartWeight e x ^ 2) =
      (fun g : End₃ => g.det) ∘ chartMetric e := funext (chartWeight_sq e)
  rw [heq] at hw'
  have h := DFunLike.congr_fun (hw'.unique hd) u
  rw [ContinuousLinearMap.comp_apply, av_metric_rate he hs hy, av_det_congruence,
    ← chartWeight_sq, smul_apply, smul_eq_mul] at h
  apply mul_left_cancel₀ (show (2 : ℝ) * chartWeight e y ≠ 0 from
    mul_ne_zero (by norm_num) (chartWeight_pos he hs hy).ne')
  norm_num at h
  rw [h]
  ring

end RemovableSingularityLean.LocalGeometry
