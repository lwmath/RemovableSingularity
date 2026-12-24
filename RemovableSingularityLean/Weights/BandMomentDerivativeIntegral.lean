/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVShape
public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.Weights.BandCubeFrameGerm
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity

/-!
# The integrated derivative energy in the trace estimate

§7. A continuous choice of unit normal gives measurable
tangential projections. They agree pointwise with those in the radial
derivative bound. Only the closed support of the test is needed for
the coefficients of the energy.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Filter Topology MeasureTheory Real LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

theorem band_moment_derivative_integral {S : Set E3} {N Z : E3 → E3}
    {f s G : E3 → ℝ} {M : Fin 3 → E3 → E3}
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hf : ContinuousOn f S) (hs₀ : ContinuousOn s (closure {x ∈ S | f x ≠ 0}))
    (hZ : ContinuousOn Z (closure {x ∈ S | f x ≠ 0}))
    (hM : ∀ i : Fin 3, MemLp (M i) 2 ((μ).restrict S)) (hG : IntegrableOn G S μ)
    (hle : ∀ᵐ x ∂(μ).restrict S, f x^2 * (‖Z x‖^2 +
      s x^2 * (∑ i : Fin 3, ‖svProj (N x) (M i x)‖^2)) ≤ G x) :
    let D := fun x => √(∑ i : Fin 3, ‖svProj (gapBaseNormal S x x) (M i x)‖^2)
    let E := fun x => f x^2 * (‖Z x‖^2 + s x^2 * D x^2)
    IntegrableOn E S μ ∧ (∫ x in S, E x ∂μ) ≤ ∫ x in S, G x ∂μ := by
  intro D E
  let ν := (μ).restrict S
  let B := closure {x ∈ S | f x ≠ 0}
  let v := fun x => ∑ i : Fin 3, ‖svProj (N x) (M i x)‖^2
  have hS := measurableSet_gap_surface hs
  have hB : MeasurableSet B := isClosed_closure.measurableSet
  have hN : AEMeasurable N ν := hc.aemeasurable hS
  have hv (i : Fin 3) : AEMeasurable (fun x => svProj (N x) (M i x)) ν := by
    have hm := (hM i).aestronglyMeasurable.aemeasurable
    exact hm.sub ((hN.inner (𝕜 := ℝ) hm).smul hN)
  have hv' : AEMeasurable v ν :=
    Finset.univ.aemeasurable_fun_sum fun i _ => (hv i).norm.pow_const (2:ℕ)
  have hD (x) (hx : x ∈ S) : D x^2 = v x := by
    obtain ⟨g,hg,he⟩ := flux_normal_chart hs hx (hc x hx) (eventually_mem_nhdsWithin.mono hn)
    have hproj : svProj (gapBaseNormal S x x) = svProj (N x) := by
      rw [he.self_of_nhdsWithin hx]
      exact band_cube_proj_sign ((tube_local_shape hs hx hg).imp And.left And.left)
    unfold D v
    rw [hproj,sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hs' : AEMeasurable (B.indicator s) ν :=
    (aemeasurable_indicator_iff hB).mpr (hs₀.aemeasurable hB)
  have hz : AEMeasurable (B.indicator Z) ν :=
    (aemeasurable_indicator_iff hB).mpr (hZ.aemeasurable hB)
  have hm : AEMeasurable E ν := by
    refine (((hf.aemeasurable hS).pow_const (2:ℕ)).mul
      ((hz.norm.pow_const (2:ℕ)).add ((hs'.pow_const (2:ℕ)).mul hv'))).congr ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    by_cases h : f x = 0
    · simp [E,h]
    have hb : x ∈ B := subset_closure ⟨hx,h⟩
    simp only [Pi.mul_apply,Pi.add_apply,indicator_of_mem hb,E,hD x hx]
  have h : ∀ᵐ x ∂ν, E x ≤ G x := by
    filter_upwards [ae_restrict_mem hS,hle] with x hx hx'
    unfold E
    rw [hD x hx]
    exact hx'
  have hi : IntegrableOn E S μ := by
    refine hG.mono' hm.aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    rwa [Real.norm_of_nonneg (show 0 ≤ E x by unfold E; positivity)]
  exact ⟨hi,integral_mono_ae hi hG h⟩

end RemovableSingularityLean.Weights
