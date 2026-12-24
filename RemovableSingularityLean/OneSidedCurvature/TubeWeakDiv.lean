/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherWindowVariation
public import RemovableSingularityLean.OneSidedCurvature.TubeField
public import RemovableSingularityLean.RemovalCriteria.StrongEquation
import RemovableSingularityLean.RemovalCriteria.MovingField
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Weak divergence of the height flux

§4. Test the actual first variation with a scalar
multiple of the scaled reference Cahn–Hoffman field. The derivative
of the scalar pairs with W in the original surface measure.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry FiniteGenus RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff Manifold

local notation "B" => ball (0 : E3) 1
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {F : E3 → E3 → ℝ} {S U : Set E3} {l : ℝ} {x : E3}
    (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (y,z))

open MeasureTheory

@[expose] noncomputable def tubeDirection (F : E3 → E3 → ℝ) (h : E3 → ℝ) (y : E3) : E3 :=
  (‖gradient h y‖ / F y (leafNormal h y)) • cahnHoffman F (leafNormal h) y

theorem tube_direction_test {h φ : E3 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hY : DifferentiableAt ℝ (tubeDirection F h) x) (n : E3) :
    firstVariationDensity F (φ • tubeDirection F h) x n =
      φ x * firstVariationDensity F (tubeDirection F h) x n +
        fderiv ℝ φ x (tubeFlux (F x) ‖gradient h x‖ (leafNormal h x) n) := by
  let L := fderiv ℝ φ x
  let Y := tubeDirection F h x
  have he : ∑ i, ⟪b₃ i,L.smulRight Y (b₃ i)⟫ = L Y := by
    conv => rhs; rw [← (b₃).sum_repr' Y,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smulRight_apply,real_inner_smul_right,map_smul,smul_eq_mul,mul_comm]
  rw [firstVariationDensity_smul hφ hY,anisotropicContraction,he,
    ContinuousLinearMap.smulRight_apply,real_inner_smul_right]
  unfold Y L tubeDirection cahnHoffman tubeFlux
  simp only [map_smul,map_sub,smul_eq_mul,real_inner_smul_right,
    real_inner_comm n (gradient (F x) (leafNormal h x))]
  ring

include hl hb hh hf in
theorem tube_weak_div {h φ : E3 → ℝ} {ν : E3 → E3} {V : Set E3}
    (hs : embedded_surface S) (hstat : stationary F S U) (hu : U ⊆ B)
    (hν : Measurable ν) (hn : ∀ y ∈ S, euclideanUnitNormal S y (ν y))
    (ho : IsOpen V) (hk : IsCompact (closure V)) (hv : closure V ⊆ U)
    (hY : ∀ y ∈ V, ContDiffAt ℝ 1 (tubeDirection F h) y)
    (hc : ContDiff ℝ 1 φ) (ht : tsupport φ ⊆ V) :
    IntegrableOn (fun y => φ y * firstVariationDensity F (tubeDirection F h) y (ν y) +
      fderiv ℝ φ y (tubeFlux (F y) ‖gradient h y‖ (leafNormal h y) (ν y)))
      (S ∩ V) (surfaceMeasure E3) ∧
    (∫ y in S ∩ V, φ y * firstVariationDensity F (tubeDirection F h) y (ν y) +
      fderiv ℝ φ y (tubeFlux (F y) ‖gradient h y‖ (leafNormal h y) (ν y))
      ∂surfaceMeasure E3) = 0 := by
  let X := φ • tubeDirection F h
  have hX : ContDiff ℝ 1 X := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ V
    · exact hc.contDiffAt.smul (hY x hx)
    apply (contDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport φ from
      fun h => hx (ht h))] with z hz
    simp [X,show φ z = 0 from hz]
  have hx : tsupport X ⊆ V := (tsupport_smul_subset_left _ _).trans ht
  have hzero := higher_window_firstVariation hl hb hh hf hs hstat hu hν hn ho hk hv hX hx
  have hm := (higher_window_measure hl hb hstat hu ho hk hv).1
  have heq : EqOn (fun y => firstVariationDensity F X y (ν y))
      (fun y => φ y * firstVariationDensity F (tubeDirection F h) y (ν y) +
        fderiv ℝ φ y (tubeFlux (F y) ‖gradient h y‖ (leafNormal h y) (ν y))) (S ∩ V) :=
    fun y hy => tube_direction_test (hc.differentiable one_ne_zero y)
      ((hY y hy.2).differentiableAt one_ne_zero) (ν y)
  exact ⟨hzero.1.congr_fun heq hm, (setIntegral_congr_fun hm heq.symm).trans hzero.2⟩

end RemovableSingularityLean.OneSidedCurvature
