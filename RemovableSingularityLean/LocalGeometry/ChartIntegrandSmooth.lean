/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.LocalGeometry.ChartIntegrand
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differentiability of the transformed integrand

§2. Lift base points and vectors by the tangent map of
the inverse chart. The metric entries are pairings of lifted basis vectors,
which gives fourth-order regularity of the metric and its volume factor.
The transformed integrand is then jointly C³ off the zero section.
-/

public section

open scoped Bundle ContDiff Manifold
open Bundle

noncomputable section

namespace RemovableSingularityLean.LocalGeometry

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

/-- Restriction to one tangent space preserves regularity away from zero. -/
theorem contDiffAt_integrand_fiber (hG : elliptic_integrand G) (x : N)
    {v : TangentSpace I₃ x} (hv : v ≠ 0) : ContDiffAt ℝ 3 (G x) v := by
  let i : TangentSpace I₃ x → TangentBundle I₃ N := fun w => ⟨x, w⟩
  have hi : ContMDiffAt 𝓘(ℝ, TangentSpace I₃ x) (I₃).tangent 3 i v := by
    refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_const, ?_⟩
    let τ := trivializationAt E3 (fun p : N => TangentSpace I₃ p) x
    have hτ : x ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    change ContMDiffAt _ _ _ (fun w : TangentSpace I₃ x => (τ ⟨x, w⟩).2) v
    simp_rw [← τ.continuousLinearMapAt_apply_of_mem ℝ hτ]
    exact (τ.continuousLinearMapAt ℝ x).contDiff.contDiffAt.contMDiffAt
  exact ((hG.2.1 x v hv).comp v hi).contDiffAt

omit [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
/-- Smoothly varying input vectors lift to a smooth map into the tangent bundle. -/
theorem contMDiffAt_chartLift (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {p : H}
    {f u : H → E3} (hf : ContDiffAt ℝ 4 f p) (hu : ContDiffAt ℝ 4 u p)
    (hy : f p ∈ e.target) :
    ContMDiffAt 𝓘(ℝ, H) (I₃).tangent 4
      (fun q => TotalSpace.mk' E3 (e.symm (f q)) (chartLift e (f q) (u q))) p := by
  let F : H → TangentBundle I₃ E3 := fun q => ⟨f q, u q⟩
  have hF : ContMDiffAt 𝓘(ℝ, H) (I₃).tangent 4 F p := by
    refine contMDiffAt_totalSpace_iff.mpr ⟨hf.contMDiffAt, ?_⟩
    convert! hu.contMDiffAt with q
    simp [F]
  have he : ContMDiffAt I₃ I₃ ∞ e.symm (F p).1 :=
    hs.contMDiffAt (e.open_target.mem_nhds hy)
  have ht : ContMDiffAt (I₃).tangent (I₃).tangent 4 (tangentMap I₃ I₃ e.symm) (F p) :=
    he.contMDiffAt_tangentMap (by simp)
  exact ht.comp p hF

section Metric

variable (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target) {y : E3} (hy : y ∈ e.target)

include hs hy

private theorem contDiffAt_chartMetric_inner (u v : E3) :
    ContDiffAt ℝ 4 (fun w => inner ℝ (chartMetric e w u) v) y := by
  simp_rw [inner_chartMetric]
  have h (z : E3) := contMDiffAt_chartLift hs (p := y) contDiffAt_id
    (contDiffAt_const (c := z)) hy
  exact ((h u).inner_bundle (h v)).contDiffAt

private theorem contDiffAt_chartMetric_entry (b : OrthonormalBasis (Fin 3) ℝ E3)
    (i j : Fin 3) :
    ContDiffAt ℝ 4 (fun w => LinearMap.toMatrix b.toBasis b.toBasis
      (chartMetric e w).toLinearMap i j) y := by
  simp_rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply,
    real_inner_comm _ (b i)]
  exact contDiffAt_chartMetric_inner hs hy (b j) (b i)

/-- The pullback metric varies C⁴ as an endomorphism. -/
theorem contDiffAt_chartMetric : ContDiffAt ℝ 4 (chartMetric e) y := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let C : (E3 →L[ℝ] E3) ≃ₗ[ℝ] (Fin 3 → Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap.symm.trans
      ((LinearMap.toMatrix b.toBasis b.toBasis).trans (Matrix.ofLinearEquiv ℝ).symm)
  have hc : ContDiffAt ℝ 4 (fun w => C (chartMetric e w)) y :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      contDiffAt_chartMetric_entry hs hy b i j
  have hd : ContDiffAt ℝ 4 C.symm (C (chartMetric e y)) :=
    C.symm.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt
  have h := hd.comp y hc
  simpa only [Function.comp_def, C.symm_apply_apply] using h

private theorem contDiffAt_chartMetric_det :
    ContDiffAt ℝ 4 (fun w => (chartMetric e w).det) y := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  simp_rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_three]
  repeat' first | apply ContDiffAt.sub | apply ContDiffAt.add | apply ContDiffAt.mul
  all_goals exact contDiffAt_chartMetric_entry hs hy b _ _

end Metric

variable (he : ContMDiffOn I₃ I₃ ∞ e e.source)
  (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target) {y z : E3}

include he hs

theorem contDiffAt_chartMetric_inverse (hy : y ∈ e.target) :
    ContDiffAt ℝ 4 (fun w => (chartMetric e w).inverse) y :=
  (chartMetric_isInvertible he hs hy).contDiffAt_map_inverse.comp y
    (contDiffAt_chartMetric hs hy)

theorem contDiffAt_chartWeight (hy : y ∈ e.target) : ContDiffAt ℝ 4 (chartWeight e) y := by
  have hp : (chartMetric e y).det ≠ 0 := by
    rw [← chartWeight_sq]
    exact (pow_pos (chartWeight_pos he hs hy) 2).ne'
  rw [show chartWeight e = (fun w => √(chartMetric e w).det) from
    funext (chartWeight_eq_sqrt_det e)]
  exact (contDiffAt_chartMetric_det hs hy).sqrt hp

/-- The inverse metric and the lift may vary jointly with the normal. -/
theorem contMDiffAt_chartNormal (hy : y ∈ e.target) (z : E3) :
    ContMDiffAt 𝓘(ℝ, E3 × E3) (I₃).tangent 4
      (fun p => TotalSpace.mk' E3 (e.symm p.1) (chartNormal e p.1 p.2)) (y, z) := by
  have hi : ContDiffAt ℝ 4 (fun p : E3 × E3 => (chartMetric e p.1).inverse) (y, z) :=
    (contDiffAt_chartMetric_inverse he hs hy).comp (y, z) contDiffAt_fst
  exact contMDiffAt_chartLift hs contDiffAt_fst (hi.clm_apply contDiffAt_snd) hy

/-- Joint C³ regularity on the chart target away from the zero section. -/
theorem contDiffAt_chartIntegrand (hG : elliptic_integrand G) (hy : y ∈ e.target)
    (hz : z ≠ 0) : ContDiffAt ℝ 3 (chartIntegrand e G) (y, z) := by
  have hB : chartNormal e y z ≠ 0 := by
    exact fun h => hz ((chartNormal_bijective he hs hy).1 (h.trans (map_zero _).symm))
  have hF := (contMDiffAt_chartNormal he hs hy z).of_le (show 3 ≤ (4 : ℕ∞ω) by norm_cast)
  have hw : ContDiffAt ℝ 3 (fun p : E3 × E3 => chartWeight e p.1) (y, z) :=
    ((contDiffAt_chartWeight he hs hy).of_le (by norm_cast)).comp (y, z) contDiffAt_fst
  have hc := (hG.2.1 (e.symm y) _ hB).comp (y, z)
    (f := fun p : E3 × E3 => TotalSpace.mk' E3 (e.symm p.1) (chartNormal e p.1 p.2)) hF
  exact hw.mul hc.contDiffAt

end RemovableSingularityLean.LocalGeometry
