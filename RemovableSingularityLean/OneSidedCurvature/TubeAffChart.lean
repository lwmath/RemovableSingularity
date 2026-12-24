/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffCoeff
public import RemovableSingularityLean.OneSidedCurvature.TubeAffShape
public import RemovableSingularityLean.OneSidedCurvature.TubeAffModel
public import RemovableSingularityLean.OneSidedCurvature.TubeAffEquation
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# The chart flux and source as a sum of ambient coefficients

§4. Local agreement with the reference normal determines
each scalar coefficient and its chart differential. The reciprocal
frame then projects the ambient coefficient gradient onto the current
tangent plane. This gives one common formula in the two charts.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ

theorem tube_aff_chart {X N m : Plane → E3} {x : Plane}
    {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3} {e : E3} {w : E3 → ℝ}
    (F : E3 → E3 → ℝ) (t : E3)
    (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x)) (hn : ‖N x‖ = 1)
    (ht : ∀ i, ⟪N x,D X x (b i)⟫ = 0)
    (hf : Orthonormal ℝ (f x)) (htan : ∀ i, ⟪N x,f x i⟫ = 0)
    (hA : A x (N x) = 0) (hm : m =ᶠ[𝓝 x] leafNormal (graphHeight e w) ∘ X) :
    let c := fun j y => ⟪b₃ j,svProj (leafNormal (graphHeight e w) y) t⟫
    (∀ j, DifferentiableAt ℝ (c j) (X x)) →
    (tubeChartZ F X N m t x,tubeChartG F X N m A f t x) =
      ∑ j : Fin 3, tubeAffModel F (b₃ j) (c j (X x)) (gradient (c j) (X x)) (A x) (X x,N x) := by
  intro c hd
  let d := fun j y => ⟪b₃ j,svProj (m y) t⟫
  have he (j) : d j =ᶠ[𝓝 x] c j ∘ X := by
    filter_upwards [hm] with y hy
    simp only [d,c,hy,Function.comp_apply]
  have hv (j) : d j x = c j (X x) := (he j).self_of_nhds
  have hg (j) : svGrad X (d j) x = svProj (N x) (gradient (c j) (X x)) := by
    refine Eq.trans ?_ (tube_aff_sv_grad hc hi hn ht (hd j))
    simp only [svGrad,(he j).fderiv_eq]
  have hpair (j) :
      tubeAffModel F (b₃ j) (c j (X x)) (gradient (c j) (X x)) (A x) (X x,N x) =
        (tubeAffZ F (X x,N x) (b₃ j) (d j x) (svGrad X (d j) x),
          tubeAffG F (X x,N x) (A x) (f x) (b₃ j) (d j x) (svGrad X (d j) x)) := by
    rw [hv,hg,tube_aff_model_eq hn hf htan hA]
  apply Prod.ext
  · simp only [hpair,Prod.fst_sum]
    rfl
  simp only [hpair,Prod.snd_sum]
  rfl

end RemovableSingularityLean.OneSidedCurvature
