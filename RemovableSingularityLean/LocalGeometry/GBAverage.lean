/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBFlux
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Positivity

/-!
# Differentiation of elliptic averages

§2. Only two classical derivatives of the function
being averaged enter the formula.
-/

public section

namespace RemovableSingularityLean.LocalGeometry.GraphBound

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {ν t : ℝ} {a : Fin 3 → ℝ} {w : E → ℝ}

/-- Unnormalized elliptic average at scale t. -/
@[expose] noncomputable def avg (k g : E → ℝ) (x : E) (t : ℝ) : ℝ :=
  ∫ z, k z * g (x + t • z)

theorem avg_zero (k g : E → ℝ) (x : E) :
    avg k g x 0 = (∫ z, k z) * g x := by simp [avg, integral_mul_const]

theorem avg_deriv {k g : E → ℝ} (hk : Continuous k)
    (hs : tsupport k ⊆ closedBall (0 : E) 1) (hg : ContDiff ℝ 1 g) (x : E) (t : ℝ) :
    HasDerivAt (avg k g x) (∫ z, k z * D g (x + t • z) z) t := by
  let F := fun (s : ℝ) (z : E) => k z * g (x + s • z)
  let G := fun (s : ℝ) (z : E) => k z * D g (x + s • z) z
  have hc := hg.continuous_fderiv one_ne_zero
  have hF (s) : Integrable (F s) :=
    weighted_integrable hk hs (hg.continuous.comp
      (by fun_prop : Continuous (fun z : E => x + s • z)))
  have hG : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G
    fun_prop
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn hG.continuousOn
  have hb : Integrable ((closedBall (0 : E) 1).indicator fun _ => B) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) (hF t)
    ((hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ hb ?_).2
  · filter_upwards with z s h
    by_cases hz : z ∈ closedBall (0 : E) 1
    · rw [indicator_of_mem hz]
      exact hB (s,z) ⟨h,hz⟩
    · have hzero := image_eq_zero_of_notMem_tsupport (show z ∉ tsupport k from fun h => hz (hs h))
      simp [indicator_of_notMem hz, G, hzero]
  · filter_upwards with z s _
    have hd : HasDerivAt (fun r : ℝ => x + r • z) z s := by
      simpa using (((hasDerivAt_id' s).smul_const z).const_add x)
    exact (((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hd).const_mul _)

@[expose] noncomputable def partialG (w : E → ℝ) (i : Fin 2) (y : E) : ℝ :=
  D w y (e i)

theorem partialG_cd (hw : ContDiff ℝ 2 w) (i : Fin 2) :
    ContDiff ℝ 1 (partialG w i) :=
  (hw.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

theorem elliptic_deriv (hw : ContDiff ℝ 2 w)
    (hν : 0 < ν) (ha : ∀ z, ν * ‖z‖ ^ 2 ≤ quad a z)
    (x : E) (ht : 0 < t) (i : Fin 2) :
    HasDerivAt (fun s => determinant a * avg (kernel ν a) (partialG w i) x s)
      (avg (moment ν a i) (traceH a w) x t) t := by
  have h := (avg_deriv (kernel_cd ν a).continuous (kernel_support hν ha)
    (partialG_cd hw i) x t).const_mul (determinant a)
  have he (y z : E) : D (partialG w i) y z = D (D w) y z (e i) := by
    have hd := ((hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero y).hasFDerivAt
    unfold partialG
    rw [(hd.clm_apply (hasFDerivAt_const (e i) y)).fderiv]
    simp
  simp_rw [he] at h
  rw [flux_identity hw hν ha x ht i] at h
  exact h

end RemovableSingularityLean.LocalGeometry.GraphBound
