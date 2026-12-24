/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapAreaCompare
public import RemovableSingularityLean.LocalGeometry.ChartIntegrand
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Jacobian of a surface patch in a Riemannian manifold

§2. The area weight on a parameter plane is the norm determinant
of the differential into the varying tangent space. Its square is a
Gram determinant, including at a rank drop.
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

/-- Two-dimensional Jacobian of the parametrization. -/
@[expose] noncomputable def sfJac (f : Plane → N) (a : Plane) : ℝ :=
  (mfderiv I₂ I₃ f a).toLinearMap.normDet

/-- The area induced on the coordinate plane. -/
@[expose] noncomputable def sfParamArea (f : Plane → N) : Measure Plane :=
  (surfaceMeasure Plane).withDensity fun a => ENNReal.ofReal (sfJac f a)

theorem sfJac_nonneg (f : Plane → N) (a : Plane) : 0 ≤ sfJac f a :=
  LinearMap.normDet_nonneg _

theorem sfJac_pos (hi : Function.Injective (mfderiv I₂ I₃ f a)) : 0 < sfJac f a := by
  refine lt_of_le_of_ne (sfJac_nonneg f a) ?_
  intro h
  exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h.symm) (LinearMap.ker_eq_bot.mpr hi)

theorem sfJac_sq (f : Plane → N) (a : Plane) (b : OrthonormalBasis (Fin 2) ℝ Plane) :
    sfJac f a ^ 2 = (Matrix.gram ℝ (fun i => mfderiv I₂ I₃ f a (b i))).det := by
  let L : Plane ≃ₗᵢ[ℝ] TangentSpace I₂ a :=
    { (NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm.toLinearEquiv with
      norm_map' := fun v => norm_tangentSpace_vectorSpace }
  have h := (mfderiv I₂ I₃ f a).toLinearMap.normDet_sq_eq_det_gram (b.map L)
  simp only [OrthonormalBasis.map_apply] at h
  exact h

variable [IsManifold I₃ ∞ N]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

private theorem sf_continuous_inner (hf : ContMDiffAt I₂ I₃ 1 f a) (u v : Plane) :
    ContinuousAt (fun x => ⟪mfderiv I₂ I₃ f x u,mfderiv I₂ I₃ f x v⟫) a := by
  let : IsContMDiffRiemannianBundle I₃ 0 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by simp)
  have hc (w : Plane) : ContMDiffAt I₂ (I₃).tangent 0
      (fun x => TotalSpace.mk' E3 (f x) (mfderiv I₂ I₃ f x w)) a := by
    let V : Plane → TangentBundle I₂ Plane := fun x => ⟨x,w⟩
    have hV : ContMDiffAt I₂ (I₂).tangent 0 V a := by
      refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
      convert! (contMDiffAt_const (c := w)) with x
      simp [V]
    have ht : ContMDiffAt (I₂).tangent (I₃).tangent 0 (tangentMap I₂ I₃ f) (V a) :=
      hf.contMDiffAt_tangentMap (by simp)
    exact ht.comp a hV
  exact ((hc u).inner_bundle (hc v)).continuousAt

/-- The area weight varies continuously at every C¹ point. -/
theorem continuousAt_sfJac (hf : ContMDiffAt I₂ I₃ 1 f a) : ContinuousAt (sfJac f) a := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h (x : Plane) : sfJac f x =
      √(Matrix.gram ℝ (fun i => mfderiv I₂ I₃ f x (b i))).det := by
    have hh : sfJac f x ^ 2 = (Matrix.gram ℝ (fun i => mfderiv I₂ I₃ f x (b i))).det :=
      sfJac_sq f x b
    rw [← hh,Real.sqrt_sq (sfJac_nonneg f x)]
  simp_rw [funext h,Matrix.det_fin_two,Matrix.gram_apply]
  exact (((sf_continuous_inner hf _ _).mul (sf_continuous_inner hf _ _)).sub
    ((sf_continuous_inner hf _ _).mul (sf_continuous_inner hf _ _))).sqrt

end RemovableSingularityLean.LocalGeometry
