/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGap
public import RemovableSingularityLean.LocalGeometry.LogGapCutoff
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Differentiating the logarithmic gap test

§2 of `gaplemma`. Rademacher applies to the Lipschitz cutoff
in coordinates. The differential formula is independent of the metric.
A single linear map at each point converts the three covectors to vectors
in the same fiber for the weak equation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set
open scoped NNReal RealInnerProductSpace

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h φ : E → ℝ}

/-- The quotient rule in terms of the differential of the log height.
Both formulas hold wherever the cutoff is differentiable and the gap is positive. -/
theorem gap_test_hasFDerivAt {x : E} (hp : 0 < h x)
    (hh : DifferentiableAt ℝ h x) (hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ h x = h x • fderiv ℝ (fun y => Real.log (h y)) x ∧
    HasFDerivAt (fun y => φ y ^ 2 / h y)
      ((h x)⁻¹ • ((2 * φ x) • fderiv ℝ φ x -
        φ x ^ 2 • fderiv ℝ (fun y => Real.log (h y)) x)) x := by
  rw [(hh.hasFDerivAt.log hp.ne').fderiv]
  refine ⟨(smul_inv_smul₀ hp.ne' _).symm, ?_⟩
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt x hh.hasFDerivAt
  simp only [div_eq_mul_inv]
  refine ((hφ.hasFDerivAt.pow 2).fun_mul hi).congr_fderiv ?_
  ext v
  simp only [Function.comp_apply, add_apply, smul_apply, sub_apply, smul_eq_mul, two_smul,
    Nat.reduceSub, pow_one]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s : Set E} {μ ν : Measure E} [ν.IsAddHaarMeasure] {K : ℝ≥0}

/-- Chart form of the a.e. derivative formula. It suffices that the base
measure on the positive locus be absolutely continuous in this chart. -/
theorem ae_gap_test_hasFDerivAt (hs : IsOpen s) (hμ : μ.restrict s ≪ ν)
    (hp : ∀ x ∈ s, 0 < h x) (hh : ContDiffOn ℝ 1 h s) (hφ : LipschitzOnWith K φ s) :
    ∀ᵐ x ∂μ.restrict s,
      fderiv ℝ h x = h x • fderiv ℝ (fun y => Real.log (h y)) x ∧
      HasFDerivAt (fun y => φ y ^ 2 / h y)
        ((h x)⁻¹ • ((2 * φ x) • fderiv ℝ φ x -
          φ x ^ 2 • fderiv ℝ (fun y => Real.log (h y)) x)) x := by
  have hd := (hφ.ae_differentiableWithinAt_of_mem (μ := ν)).filter_mono hμ.ae_le
  filter_upwards [ae_restrict_mem hs.measurableSet, hd] with x hx hdx
  exact gap_test_hasFDerivAt (hp x hx)
    ((hh.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero)
    ((hdx hx).differentiableAt (hs.mem_nhds hx))

end Differential

/-- In a Euclidean chart with its own inner product the differential gives
this gradient. For a varying induced metric use the fiber map below. -/
theorem ae_gap_test_hasGradientAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {μ ν : Measure E} [ν.IsAddHaarMeasure] {K : ℝ≥0} {h φ : E → ℝ}
    (hs : IsOpen s) (hμ : μ.restrict s ≪ ν) (hp : ∀ x ∈ s, 0 < h x)
    (hh : ContDiffOn ℝ 1 h s) (hφ : LipschitzOnWith K φ s) :
    ∀ᵐ x ∂μ.restrict s,
      HasGradientAt (fun y => φ y ^ 2 / h y)
        ((h x)⁻¹ • ((2 * φ x) • gradient φ x -
          φ x ^ 2 • gradient (fun y => Real.log (h y)) x)) x := by
  filter_upwards [ae_gap_test_hasFDerivAt hs hμ hp hh hφ] with x hx
  simpa only [gradient, map_sub, map_smul] using hasFDerivAt_iff_hasGradientAt.mp hx.2

section WeakEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : E → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]

/-- §2 for an arbitrary test. In coordinates, `R x` converts a
covector to the tangent vector for the base metric at `x`. -/
@[expose] noncomputable def gapWeakIntegrand
    (R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x) (P : ∀ x, T x →ₗ[ℝ] T x)
    (B : ∀ x, T x) (c h ψ : E → ℝ) (x : E) : ℝ :=
  ⟪P x (R x (fderiv ℝ h x)) + h x • B x, R x (fderiv ℝ ψ x)⟫ +
    (⟪B x, R x (fderiv ℝ h x)⟫ + c x * h x) * ψ x

/-- §2. Specialize the general weak equation to the
admissible quotient. This supplies both integral hypotheses for the
absorption argument, without assuming the equation for that specific test.
The surface chart, area density and geometric weak equation remain external
to this calculation. -/
theorem logGapTest_of_weak_equation [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ ν : Measure E} [ν.IsAddHaarMeasure] {U : Set E} {K : ℝ≥0}
    {R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x} {P : ∀ x, T x →ₗ[ℝ] T x}
    {B : ∀ x, T x} {c h φ : E → ℝ}
    (hU : IsOpen U)
    (hcomp : ∀ x ∈ U, (∀ y ∈ connectedComponentIn U x, h y = 0) ∨
      ∀ y ∈ connectedComponentIn U x, 0 < h y)
    (hφ : LipschitzOnWith K φ U) (hc : HasCompactSupport (U.domRestrict φ))
    (hh : ContDiffOn ℝ 1 h (U ∩ {x | 0 < h x}))
    (hμ : μ.restrict (U ∩ {x | 0 < h x}) ≪ ν)
    (hweak : ∀ ψ : E → ℝ, HasCompactSupport ((U ∩ {x | 0 < h x}).domRestrict ψ) →
      (∃ C, LipschitzOnWith C ψ (U ∩ {x | 0 < h x})) →
      IntegrableOn (gapWeakIntegrand R P B c h ψ) (U ∩ {x | 0 < h x}) μ ∧
        (∫ x in U ∩ {x | 0 < h x}, gapWeakIntegrand R P B c h ψ x ∂μ) = 0) :
    let W := fun x => logGapTest (P x) (B x) (c x) (h x) (φ x)
      (R x (fderiv ℝ (fun y => Real.log (h y)) x)) (R x (fderiv ℝ φ x))
    IntegrableOn W (U ∩ {x | 0 < h x}) μ ∧ (∫ x in U ∩ {x | 0 < h x}, W x ∂μ) = 0 := by
  intro W
  let ψ := fun x => φ x ^ 2 / h x
  obtain ⟨hsupp, hlip⟩ := gap_test_admissible_of_contDiffOn hU hcomp hφ hc hh
  obtain ⟨hint, heq⟩ := hweak ψ hsupp hlip
  have hd := ae_gap_test_hasFDerivAt (isOpen_gap_loci hU hcomp).1 hμ
    (fun _ hx => hx.2) hh (hφ.mono inter_subset_left)
  have he : gapWeakIntegrand R P B c h ψ =ᵐ[μ.restrict (U ∩ {x | 0 < h x})] W := by
    filter_upwards [hd] with x hx
    simp only [gapWeakIntegrand, W, logGapTest, ψ, hx.1, hx.2.fderiv, map_smul, map_sub]
  exact ⟨hint.congr_fun_ae he, (integral_congr_ae he.symm).trans heq⟩

end WeakEquation

end RemovableSingularityLean.LocalGeometry
