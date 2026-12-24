/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnMeanSquare
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftTransport

/-!
# Mean and terminal values of a translated weight

§5. Use normalized time on each level. The square
of the mean is a contraction in the surface integral, and the
terminal displacement preserves the whole second moment.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- The average over one turn, with unavailable positions contributing zero. -/
@[expose] noncomputable def fluxShiftMean (F : ℝ → E3 → E3 → Prop)
    (s : E3 → ℝ) (w : E3 → ℝ≥0∞) (x : E3) : ℝ≥0∞ :=
  ∫⁻ u in Ioc (0 : ℝ) 1, fluxShiftPull F s (fun r => u * (2*π*r)) w x

theorem flux_shift_mean {μ : Measure E3} [SigmaFinite μ]
    {F : ℝ → E3 → E3 → Prop} (hf : FluxShiftMap F)
    {s : E3 → ℝ} (hs : AEMeasurable s μ) {w : E3 → ℝ≥0∞} (hw : Measurable w)
    (he : ∀ u ∈ Ioc (0 : ℝ) 1,
      (∫⁻ x, fluxShiftPull F s (fun r => u * (2*π*r)) (fun y => (w y)^2) x ∂μ) =
      ∫⁻ x, (w x)^2 ∂μ) :
    AEMeasurable (fluxShiftMean F s w) μ ∧
    (∫⁻ x, (fluxShiftMean F s w x)^2 ∂μ) ≤ (∫⁻ x, (w x)^2 ∂μ) ∧
    (∫⁻ x, (fluxShiftPull F s (fun r => 2*π*r) w x)^2 ∂μ) = ∫⁻ x, (w x)^2 ∂μ := by
  let W := fun x (u : ℝ) => fluxShiftPull F s (fun r => u * (2*π*r)) w x
  have hW : Measurable ((fluxShiftDomain F).indicator (w ∘ fluxShiftPoint F)) :=
    (hw.comp hf.2.1).indicator hf.1
  have hsq (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
      (∫⁻ x, (W x u)^2 ∂μ) = ∫⁻ x, (w x)^2 ∂μ := by
    refine Eq.trans ?_ (he u hu)
    apply lintegral_congr
    intro x
    by_cases h : (u * (2*π*s x),x) ∈ fluxShiftDomain F <;>
      simp [W,fluxShiftPull,Set.indicator,h]
  have hm : AEMeasurable (Function.uncurry W) (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    hW.comp_aemeasurable ((measurable_snd.aemeasurable.mul
      (aemeasurable_const.mul hs.comp_fst)).prodMk measurable_fst.aemeasurable)
  have hu (x) : Measurable (W x) :=
    hW.comp ((measurable_id.mul measurable_const).prodMk measurable_const)
  obtain ⟨ha,hb⟩ := flux_turn_mean_square hm hu (fun u h => (hsq u h).le)
  refine ⟨ha,hb,?_⟩
  simpa only [W,one_mul] using hsq 1 ⟨zero_lt_one,le_rfl⟩

end RemovableSingularityLean.IntrinsicFlux
