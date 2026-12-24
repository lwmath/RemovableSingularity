/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFAreaJacobian
public import RemovableSingularityLean.LocalGeometry.ChartMetric
import RemovableSingularityLean.LocalGeometry.ChartCenter
import RemovableSingularityLean.LocalGeometry.LogGapMetric
import Mathlib.Tactic.NormNum

/-!
# Distances and areas at an orthonormal chart center

§2. The derivative of the chart preserves the Gram matrix at the
chosen point. On a sufficiently small patch, the comparison of the
Riemannian distance with the coordinate distance is arbitrarily close
to an isometry.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Metric Filter Bundle
open scoped Topology ENNReal Bundle ContDiff Manifold RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, Plane)
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  {f : Plane → N} {k : Set Plane} {a : Plane}

variable [IsManifold I₃ ∞ N] {e : OpenPartialHomeomorph N E3}

private theorem sf_coord_inner
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) {x : N} (hx : x ∈ e.source)
    (h₀ : e x = 0) (hm : chartMetric e 0 = ContinuousLinearMap.id ℝ E3)
    (u v : TangentSpace I₃ x) :
    ⟪(mfderiv I₃ I₃ e x u : E3), (mfderiv I₃ I₃ e x v : E3)⟫ = ⟪u,v⟫ := by
  obtain ⟨y,hy,rfl⟩ := e.symm.surjOn hx
  rw [e.right_inv hy] at h₀
  subst y
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hs := contMDiffOn_symm_of_mem_maximalAtlas he
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨hc.mdifferentiableOn (by simp), hs.mdifferentiableOn (by simp)⟩
  obtain ⟨s,rfl⟩ := (chartLift_bijective hc hs hy).2 u
  obtain ⟨t,rfl⟩ := (chartLift_bijective hc hs hy).2 v
  have h (z : E3) : mfderiv I₃ I₃ e (e.symm 0) (chartLift e 0 z) = (z : E3) :=
    DFunLike.congr_fun (hd.comp_symm_deriv hy) z
  rw [h,h,← inner_chartMetric,hm,ContinuousLinearMap.id_apply]
  rfl

private theorem sf_coord_data
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hx : f a ∈ e.source)
    (h₀ : e (f a) = 0) (hm : chartMetric e 0 = ContinuousLinearMap.id ℝ E3)
    (hf : ContMDiffAt I₂ I₃ 1 f a) (hi : Function.Injective (mfderiv I₂ I₃ f a)) :
    ContDiffAt ℝ 1 (e ∘ f) a ∧ Function.Injective (fderiv ℝ (e ∘ f) a) ∧
      gapJac (e ∘ f) a = sfJac f a := by
  have hd := contMDiffAt_of_mem_maximalAtlas he hx
  have hc : ContDiffAt ℝ 1 (e ∘ f) a :=
    contMDiffAt_iff_contDiffAt.mp ((hd.of_le (by simp)).comp a hf)
  have heq : fderiv ℝ (e ∘ f) a = (mfderiv I₃ I₃ e (f a)).comp (mfderiv I₂ I₃ f a) := by
    have hh := mfderiv_comp a (hd.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have hmd : e.MDifferentiable I₃ I₃ :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  refine ⟨hc,heq.symm ▸ (hmd.mfderiv_injective hx).comp hi,?_⟩
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hg (i j : Fin 2) :
      ⟪fderiv ℝ (e ∘ f) a (b i), fderiv ℝ (e ∘ f) a (b j)⟫ =
      ⟪mfderiv I₂ I₃ f a (b i), mfderiv I₂ I₃ f a (b j)⟫ := by
    rw [heq]
    exact sf_coord_inner he hx h₀ hm _ _
  rw [← sq_eq_sq₀ (gapJac_nonneg _ _) (sfJac_nonneg _ _)]
  have hh : gapJac (e ∘ f) a ^ 2 = (Matrix.gram ℝ (fun i => fderiv ℝ (e ∘ f) a (b i))).det :=
    (fderiv ℝ (e ∘ f) a).toLinearMap.normDet_sq_eq_det_gram b
  rw [hh,sfJac_sq f a b]
  apply congrArg Matrix.det
  ext i j
  exact hg i j

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N]

/-- At each immersion point there is a model-space tangent map with the same
two-dimensional Jacobian controlling all the secants in a neighborhood. -/
theorem sf_metric_comparison (hf : ContMDiffAt I₂ I₃ 1 f a)
    (hi : Function.Injective (mfderiv I₂ I₃ f a)) {K : ℝ} (hK : 1 < K) :
    ∃ (A : Plane →L[ℝ] E3) (U : Set Plane), A.toLinearMap.normDet = sfJac f a ∧
      IsOpen U ∧ a ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U,
        edist (f y) (f z) ≤ ENNReal.ofReal K ^ 2 * edist (A y) (A z) ∧
        edist (A y) (A z) ≤ ENNReal.ofReal K ^ 2 * edist (f y) (f z) := by
  obtain ⟨e,he,hx,h₀,hm⟩ := exists_centered_chart (f a)
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hs := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨hd,hj,hJ⟩ := sf_coord_data he hx h₀ hm hf hi
  obtain ⟨U,hu,h₁,_,h₂⟩ := chart_metric_comparison hc hs (e.map_source hx) hK
  obtain ⟨V,hv,h₃,h₄⟩ := gap_metric_comparison hd hj hK
  obtain ⟨W,hw,ho,ha⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hd.continuousAt (hu.mem_nhds h₁)) (hf.continuousAt (e.open_source.mem_nhds hx)))
  have hi' : Isometry (chartLift e (e (f a))) := by
    refine AddMonoidHomClass.isometry_of_norm _ fun v => ?_
    rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner,← inner_chartMetric,h₀,hm]
    rfl
  refine ⟨_,V ∩ W,hJ,hv.inter ho,⟨h₃,ha⟩,?_⟩
  intro y hy z hz
  have h := h₂ _ (hw hy.2).1 _ (hw hz.2).1
  simp only [Function.comp_apply,e.left_inv (hw hy.2).2,e.left_inv (hw hz.2).2,
    hi'.edist_eq] at h
  obtain ⟨ha',hb'⟩ := h₄ y hy.1 z hz.1
  have hk := zero_le_one.trans hK.le
  rw [sq,mul_assoc,mul_assoc]
  constructor
  · apply h.1.trans
    apply mul_le_mul_right
    rw [edist_dist,edist_dist,← ENNReal.ofReal_mul hk]
    exact ENNReal.ofReal_le_ofReal ha'
  · refine le_trans ?_ (mul_le_mul_right h.2 _)
    rw [edist_dist,edist_dist,← ENNReal.ofReal_mul hk]
    exact ENNReal.ofReal_le_ofReal hb'

end RemovableSingularityLean.LocalGeometry
