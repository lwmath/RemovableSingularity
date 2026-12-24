/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVHorizontalWeight
public import RemovableSingularityLean.LocalGeometry.AVAreaChart
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
import Mathlib.Tactic.Ring

/-!
# Variation of the area vector against a parallel test vector

§2. It suffices that the test vector be parallel at the
initial time. The resulting formula therefore applies to every initial
vector and does not require the variation to have second derivatives.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Filter Set Topology RemovalCriteria
open scoped Bundle ContDiff Manifold RealInnerProductSpace

local notation "End₃" => E3 →L[ℝ] E3

private theorem av_continuous_spatial_det :
    Continuous (fun A : End₃ => (spatialMatrix A).det) := by
  have hm (i j : Fin 3) : Continuous (fun A : End₃ => spatialMatrix A i j) :=
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  simp only [Matrix.det_fin_three]
  fun_prop

open CovariantDerivative

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "T" => TangentSpace I₃

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => T x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → T x → ℝ} {y z : E3}
  (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)

include he hs

private theorem av_area_pair_chart (hy : y ∈ e.target) {q : E3} (hq : q ∈ e.target)
    {x : N} (hx : x = e.symm q) {B : T (e.symm y) →L[ℝ] T x}
    {M : End₃} (hm : 0 < (spatialMatrix M).det)
    (hB : HEq (B ∘L chartLift e y) (chartLift e q ∘L M))
    {W : T x} {v : E3} (hW : HEq W (chartLift e q v)) (z : E3) :
    ⟪avArea B (chartNormal e y z), W⟫ =
      chartWeight e q / chartWeight e y * ⟪cofactorNormal M z, v⟫ := by
  subst x
  have heq : ∀ w, B (chartLift e y w) = chartLift e q (M w) :=
    DFunLike.congr_fun (eq_of_heq hB)
  rw [eq_of_heq hW, (avArea_chart he hs hy hq hm heq).2, real_inner_smul_left,
    inner_chartNormal_chartLift he hs hq]

omit he hs in
/-- An affine extension is parallel to first order at the base point. -/
theorem av_parallel_test (e : OpenPartialHomeomorph N E3) (y u w : E3) :
    ∃ v : ℝ → E3, v 0 = w ∧ HasDerivAt v (-(chartConnection e y u (v 0))) 0 := by
  let a := -(chartConnection e y u w)
  let v (t : ℝ) := w + t • a
  have h₀ : v 0 = w := by simp [v]
  refine ⟨v,h₀,?_⟩
  rw [h₀]
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add w

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]

/-- The area vector has covariant derivative `(tr A) n − A* n`, tested
against arbitrary vectors parallel to first order along the point path. -/
theorem av_area_rate (hy : y ∈ e.target) (z u : E3) (L : End₃)
    (A : T (e.symm y) →L[ℝ] T (e.symm y))
    (ha : ∀ v, A (chartLift e y v) = chartLift e y (L v + chartConnection e y u v))
    {p : ℝ → E3} {M : ℝ → End₃} {c : ℝ → N}
    (B : (t : ℝ) → T (e.symm y) →L[ℝ] T (c t))
    (hp₀ : p 0 = y) (hp : HasDerivAt p u 0)
    (hM₀ : M 0 = ContinuousLinearMap.id ℝ E3) (hM : HasDerivAt M L 0)
    (hB : ∀ᶠ t in 𝓝 0, c t = e.symm (p t) ∧
      HEq (B t ∘L chartLift e y) (chartLift e (p t) ∘L M t))
    (v : ℝ → E3) (hv : HasDerivAt v (-(chartConnection e y u (v 0))) 0)
    (W : (t : ℝ) → T (c t))
    (hW : ∀ᶠ t in 𝓝 0, HEq (W t) (chartLift e (p t) (v t))) :
    HasDerivAt (fun t => ⟪avArea (B t) (chartNormal e y z), W t⟫)
      ⟪LinearMap.trace ℝ _ A.toLinearMap • chartNormal e y z - A.adjoint (chartNormal e y z),
        chartLift e y (v 0)⟫ 0 := by
  have hc : p 0 ∈ e.target := hp₀.symm ▸ hy
  have hdet : ∀ᶠ t in 𝓝 0, 0 < (spatialMatrix (M t)).det :=
    (av_continuous_spatial_det.continuousAt.comp hM.continuousAt).eventually
      (lt_mem_nhds (by rw [hM₀, spatialMatrix_id, Matrix.det_one]; exact zero_lt_one :
        0 < (spatialMatrix (M 0)).det))
  have heq : (fun t => ⟪avArea (B t) (chartNormal e y z), W t⟫) =ᶠ[𝓝 0]
      (fun t => chartWeight e (p t) / chartWeight e y * ⟪cofactorNormal (M t) z, v t⟫) := by
    filter_upwards [hp.continuousAt.eventually (e.open_target.eventually_mem hc), hB, hW,
      hdet] with t ht hb hw hm
    exact av_area_pair_chart he hs hy ht hb.1 hm hb.2 hw z
  have hw := ((contDiffAt_chartWeight he hs hc).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt 0 hp
  have h := (hw.div_const (chartWeight e y)).fun_mul
    ((hasDerivAt_cofactorNormal hM₀ hM z).inner ℝ hv)
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  · rfl
  rw [Function.comp_apply, hp₀, av_chart_weight he hs hy, hM₀, cofactorNormal_id,
    inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, ha,
    inner_chartNormal_chartLift he hs hy, inner_chartNormal_chartLift he hs hy,
    inner_add_right, av_chart_trace he hs hy u L A ha, cofactorRate_pair, av_spatial_trace,
    inner_neg_right, div_self (chartWeight_pos he hs hy).ne', mul_div_cancel_left₀ _
      (chartWeight_pos he hs hy).ne']
  ring

end RemovableSingularityLean.LocalGeometry
