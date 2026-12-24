/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxExteriorArea
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Control of signed integrals by the exterior cost

§5. Use the actual polar density and the surface
area normalization. An estimate on open ray intervals suffices for
absolute integrability even when the traces at the last times differ.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

local notation "Q" => ℝ × ℝ
local notation "R" => cappedRadius
local notation "D" => intrinsicEDist

theorem flux_signed_sum {S P Z : Set E3} {d k : ℝ} {A : E3 → Q → E3 × E3}
    {w : E3 → ℝ≥0∞} {v : E3 → Q → ℝ} (hZ : Z.Finite)
    (hfin : (∫⁻ y in fluxOmega S P d k, w y ∂μ) < ⊤) :
    let J := fun p => fluxParams S P d k p (A p)
    let X := fun p q => (A p q).1
    let j := fun p => fluxPolarDensity (A p)
    (∀ p ∈ Z, IsSigmaCompact (J p)) →
    (∫⁻ y in fluxOmega S P d k, w y ∂μ) =
      E svAreaFactor * (∑' p : Z, ∫⁻ q in J p, w (X p q) * E (j p q)) →
    (∀ p ∈ Z, AEMeasurable (v p) (volume.restrict (massBeforeCut (J p)))) →
    (∀ p ∈ Z, ∀ q ∈ massBeforeCut (J p), E |v p q| ≤ w (X p q)) →
    (∀ p ∈ Z, IntegrableOn (fun q => v p q * j p q) (J p)) ∧
    Summable (fun p : Z => ∫ q in J p, v p q * j p q) ∧
    E svAreaFactor * E |∑' p : Z, ∫ q in J p, v p q * j p q| ≤
      ∫⁻ y in fluxOmega S P d k, w y ∂μ := by
  intro J X j hJ hw hm hv
  let W := fun p : Z => ∫⁻ q in J p, w (X p q) * E (j p q)
  have hc (p : Z) : J p =ᵐ[volume] massBeforeCut (J p) := by
    refine ae_eq_set.mpr ⟨(mass_before_cut (hJ p p.property)).2,?_⟩
    rw [sdiff_eq_empty.mpr (show massBeforeCut (J p) ⊆ J p from fun _ h => h.1),measure_empty]
  have hnorm (p : Z) : (∫⁻ q in J p, ‖v p q * j p q‖ₑ) ≤ W p := by
    unfold W
    rw [setLIntegral_congr (hc p),setLIntegral_congr (hc p)]
    obtain ⟨K,hK,he⟩ := (mass_before_cut (hJ p p.property)).1
    have hD : MeasurableSet (massBeforeCut (J p)) :=
      he ▸ MeasurableSet.iUnion fun n => (hK n).measurableSet
    refine setLIntegral_mono' hD fun q hq => ?_
    have hj : 0 ≤ j p q := norm_nonneg _
    rw [Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_nonneg hj,ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_left (hv p p.property q hq) _
  have hsum : (∑' p : Z, W p) < ⊤ := by
    rw [hw] at hfin
    by_contra! h
    change E svAreaFactor * (∑' p : Z, W p) < ⊤ at hfin
    rw [top_unique h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr svAreaFactor_pos).ne'] at hfin
    exact (lt_irrefl _ hfin)
  let _ : Fintype Z := hZ.fintype
  refine ⟨?_,(hasSum_fintype _).summable,?_⟩
  · intro p hp
    let z : Z := ⟨p,hp⟩
    have hvm : AEMeasurable (v p) (volume.restrict (J p)) := by
      rw [Measure.restrict_congr_set (hc z)]
      exact hm p hp
    have hj : Measurable (j p) :=
      (measurable_fderiv_apply_const ℝ (fun y => (A p y).1) (0,1)).norm
    exact ⟨(hvm.mul hj.aemeasurable).aestronglyMeasurable,
      (hnorm z).trans_lt ((le_tsum W z).trans_lt hsum)⟩
  rw [hw,← Real.eNorm_eq_ofReal_abs]
  refine mul_le_mul_right (eNorm_tsum_le_tsum_eNorm.trans ?_) _
  exact tsum_le_tsum fun p =>
    (eNorm_integral_le_lintegral_eNorm _).trans (hnorm p)


end RemovableSingularityLean.IntrinsicFlux
