/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVLipBase
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import RemovableSingularityLean.LocalGeometry.JOCoercive

/-!
# Coercivity in parameter coordinates

§2. Apply the ellipticity estimate with area measure
on the chart and return to explicit Lebesgue integrals.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

variable {s : Set Plane} {F : E3 → E3 → ℝ} {X N : Plane → E3}
  {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3}
local notation "ρ" => joArea X
local notation "W" => (fun x => ∑ i, ‖A x (f x i)‖ ^ 2)

/-- Weighted version of the Jacobi form estimate. -/
theorem sv_coercive_weighted (hs : IsOpen s) (hr : ContinuousOn ρ s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hn : ∀ x ∈ s, ‖N x‖ = 1)
    (he : ∀ x ∈ s, Orthonormal ℝ (f x))
    (ha : ∀ x ∈ s, ∀ i, ⟪N x, A x (f x i)⟫ = 0)
    {l L : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (h₂ : ∀ x ∈ s, ‖D (D (Function.uncurry F)) (X x,N x)‖ ≤ L)
    (h₃ : ∀ x ∈ s, ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (X x,N x)‖ ≤ L)
    (hell : ∀ x ∈ s, ∀ v, ⟪N x, v⟫ = 0 → l * ‖v‖ ^ 2 ≤ joP F (X x,N x) v v)
    {u : Plane → ℝ} (hQ : IntegrableOn (svForm F X N A f u) s)
    (hW : IntegrableOn (fun x => ρ x * (W x * u x ^ 2)) s)
    (hE : IntegrableOn (fun x => ρ x * (‖svGrad X u x‖ ^ 2 + u x ^ 2)) s)
    (h : 0 ≤ ∫ x in s, svForm F X N A f u x) :
    (∫ x in s, ρ x * (W x * u x ^ 2)) ≤
      ((L ^ 2 / l + 3 * L) / (l / 2)) * ∫ x in s, ρ x * (‖svGrad X u x‖ ^ 2 + u x ^ 2) := by
  let μ := (volume.restrict s).withDensity (fun x => ENNReal.ofReal (ρ x))
  have hm := (continuous_real_toNNReal.comp_continuousOn hr).aemeasurable
    (μ := volume) hs.measurableSet
  have hint (g : Plane → ℝ) :
      Integrable g μ ↔ IntegrableOn (fun x => ρ x * g x) s := by
    simpa only [μ, IntegrableOn, joArea, Function.comp_apply, ENNReal.ofReal,
      NNReal.smul_def, Real.coe_toNNReal _ (gapJac_nonneg _ _), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul₀ hm (g := g))
  have heq (g : Plane → ℝ) :
      (∫ x, g x ∂μ) = ∫ x in s, ρ x * g x := by
    simpa only [μ, joArea, Function.comp_apply, ENNReal.ofReal,
      NNReal.smul_def, Real.coe_toNNReal _ (gapJac_nonneg _ _), smul_eq_mul] using
      (integral_withDensity_eq_integral_smul₀ hm g)
  have hmem : ∀ᵐ x ∂μ, x ∈ s :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hs.measurableSet)
  have hbound := jo_coercive_of_form (μ := μ) (F := F) (X := X) (N := N)
    (e := f) (A := fun x i => A x (f x i)) hl hL
    (hmem.mono hg) (hmem.mono h₂) (hmem.mono h₃) (hmem.mono hell)
    (hmem.mono hn) (hmem.mono he) (hmem.mono ha)
    u (svGrad X u) ((hint _).mpr hQ) ((hint _).mpr hW) ((hint _).mpr hE)
  simp only [heq] at hbound
  exact hbound h

end RemovableSingularityLean.LocalGeometry
