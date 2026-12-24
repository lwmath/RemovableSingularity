/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBKernel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Cancellation for the frozen elliptic operator

§2. The radial derivative of a component of the gradient,
tested with the elliptic kernel, uses only the contracted Hessian.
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

@[expose] noncomputable def traceH (a : Fin 3 → ℝ) (w : E → ℝ) (y : E) : ℝ :=
  ∑ i, ∑ j, coeff a i j * D (D w) y (e i) (e j)

theorem traceH_continuous (hw : ContDiff ℝ 2 w) (a : Fin 3 → ℝ) :
    Continuous (traceH a w) := by
  have hc := (hw.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  unfold traceH
  fun_prop

theorem weighted_integrable {k g : E → ℝ} (hk : Continuous k)
    (hs : tsupport k ⊆ closedBall (0 : E) 1) (hg : Continuous g) :
    Integrable (fun z => k z * g z) := by
  have hc : HasCompactSupport k :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  exact (hk.mul hg).integrable_of_hasCompactSupport hc.mul_right

private theorem curl_int {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hν : 0 < ν) (ha : ∀ z, ν * ‖z‖ ^ 2 ≤ quad a z) (i j : Fin 2) :
    (∫ z, moment ν a i z * D g z (e j)) =
      -∫ z, D (moment ν a i) z (e j) * g z := by
  have hm := moment_cd ν a i
  have hs := moment_support hν ha i
  have hD : Continuous (fun z => D (moment ν a i) z (e j)) :=
    (hm.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsub : tsupport (fun z => D (moment ν a i) z (e j)) ⊆ tsupport (moment ν a i) := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro z hz
    by_contra he
    have hh : z ∉ tsupport (D (moment ν a i)) := fun h => he (tsupport_fderiv_subset ℝ h)
    exact hz (by simp [image_eq_zero_of_notMem_tsupport hh])
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (weighted_integrable hD (hsub.trans hs) hg.continuous)
    (weighted_integrable hm.continuous hs
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))
    (weighted_integrable hm.continuous hs hg.continuous)
    (fun z _ => hm.differentiable (by simp) z)
    (fun z _ => hg.differentiable one_ne_zero z)

private theorem flux_cancel (hw : ContDiff ℝ 2 w)
    (hν : 0 < ν) (ha : ∀ z, ν * ‖z‖ ^ 2 ≤ quad a z)
    (x : E) (ht : 0 < t) (k : Fin 2) :
    ∫ z, (moment ν a 0 z * D (D w) (x + t • z) (e 1) (e k) -
      moment ν a 1 z * D (D w) (x + t • z) (e 0) (e k)) = 0 := by
  have hd := hw.fderiv_right (m := 1) le_rfl
  let g := fun z : E => D w (x + t • z) (e k)
  have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have hg' (z v : E) : D g z v = t * D (D w) (x + t • z) v (e k) := by
    have hh := (hd.differentiable one_ne_zero (x + t • z)).hasFDerivAt.comp z
      (((hasFDerivAt_id (𝕜 := ℝ) z).const_smul t).const_add x)
    unfold g
    erw [(hh.clm_apply (hasFDerivAt_const (e k) z)).fderiv]
    simp
  have hi (i j : Fin 2) := weighted_integrable (moment_cd ν a i).continuous
    (moment_support hν ha i) (g := fun z => D (D w) (x + t • z) (e j) (e k)) (by
      have := hd.continuous_fderiv one_ne_zero
      fun_prop)
  have h := (curl_int hg hν ha 0 1).trans (by
    simp_rw [moment_curl]
    exact (curl_int hg hν ha 1 0).symm)
  simp_rw [hg', mul_left_comm (moment ν a _ _) t, integral_const_mul] at h
  rw [integral_sub (hi 0 1) (hi 1 0), sub_eq_zero]
  exact mul_left_cancel₀ ht.ne' h

private theorem flux_point (a : Fin 3 → ℝ) (ν : ℝ) (z : E)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (i : Fin 2) :
    determinant a * (kernel ν a z * H (e i) z) =
      moment ν a i z * (∑ j, ∑ k, coeff a j k * H (e j) (e k)) +
      (if i = 0 then -a 1 else a 0) *
        (moment ν a 0 z * H (e 1) (e 0) - moment ν a 1 z * H (e 0) (e 0)) +
      (if i = 0 then -a 2 else a 1) *
        (moment ν a 0 z * H (e 1) (e 1) - moment ν a 1 z * H (e 0) (e 1)) := by
  have he : H (e i) z = z 0 * H (e i) (e 0) + z 1 * H (e i) (e 1) := by
    conv => lhs; rw [← (e).sum_repr z]
    simp [Fin.sum_univ_two]
  rw [he]
  fin_cases i <;> simp [Fin.sum_univ_two, coeff, determinant, moment, adj] <;> ring

theorem flux_identity (hw : ContDiff ℝ 2 w)
    (hν : 0 < ν) (ha : ∀ z, ν * ‖z‖ ^ 2 ≤ quad a z)
    (x : E) (ht : 0 < t) (i : Fin 2) :
    determinant a * (∫ z, kernel ν a z * D (D w) (x + t • z) z (e i)) =
      ∫ z, moment ν a i z * traceH a w (x + t • z) := by
  have hd := (hw.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hi (i j k : Fin 2) := weighted_integrable (moment_cd ν a i).continuous
    (moment_support hν ha i) (g := fun z => D (D w) (x + t • z) (e j) (e k)) (by fun_prop)
  have htI := weighted_integrable (moment_cd ν a i).continuous
    (moment_support hν ha i) (g := fun z => traceH a w (x + t • z))
    ((traceH_continuous hw a).comp (by fun_prop : Continuous (fun z : E => x + t • z)))
  have hs (z : E) : D (D w) (x + t • z) z (e i) = D (D w) (x + t • z) (e i) z :=
    (hw.contDiffAt.isSymmSndFDerivAt (by norm_num)) _ _
  rw [← integral_const_mul]
  simp_rw [hs, flux_point]
  rw [integral_add (by exact htI.add (((hi 0 1 0).sub (hi 1 0 0)).const_mul _))
        (by exact ((hi 0 1 1).sub (hi 1 0 1)).const_mul _),
      integral_add (by exact htI) (by exact ((hi 0 1 0).sub (hi 1 0 0)).const_mul _)]
  simp only [integral_const_mul, flux_cancel hw hν ha x ht, mul_zero, add_zero, traceH]

end RemovableSingularityLean.LocalGeometry.GraphBound
