/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCutEnergyAE
import RemovableSingularityLean.IntrinsicFlux.FluxCutDiscard
import RemovableSingularityLean.IntrinsicFlux.FluxEnergyFinite
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The localized logarithmic test

§5. Use the same measurable good set as in the
return estimate. Only its discarded weight and the core weight
are needed for the cutoff derivative.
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
local notation "D" => intrinsicEDist


variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {Y : Set E3} {b : ℝ}

theorem flux_cut_energy (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hY : Y ⊆ S ∩ V) (hb : b ∈ Ioc (0:ℝ) (1/8))
    {f : E3 → ℝ} (hc : HasCompactSupport (S.domRestrict f))
    (hf : closure {x ∈ S | f x ≠ 0} ⊆ S ∩ V)
    (hl : ∃ J, LipschitzOnWith J f S) (hm : MeasurableSet Y) {L : ℝ≥0∞}
    (hbad : (∫⁻ x in Yᶜ, E (f x ^ 2 / fluxRadius S P d k x ^ 2)
      ∂(surfaceMeasure E3).restrict (fluxOmega S P d k)) ≤ L) :
    let s := fluxRadius S P d k
    let U := fluxTurnDomain S Y s b
    let χ := fluxTurnCut S Y s b
    let φ := fun z => f z * χ z
    let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
    (∃ J, LipschitzOnWith J φ U) ∧ HasCompactSupport (U.domRestrict φ) ∧
      (∀ p ∈ Y, φ p = f p) ∧ (∫⁻ x in U, fluxEnergy U φ x ∂surfaceMeasure E3) ≤
        2*W + E (2 * (80/b)^2) * (L + E (2 * (40/(k*d))^2) * W) := by
  intro s U χ φ W
  have hu : U ⊆ S := fun _ h => h.1
  obtain ⟨J,hJ⟩ := flux_cut_lipschitz (Y := Y) hs hsel hb hc hf hl
  refine ⟨⟨J,hJ.mono hu⟩,flux_cut_support hs hsel hY hb hc hf,?_,?_⟩
  · intro p hp
    exact (congrArg (f p * ·) (flux_cut_plateau hs hsel hY hb hp).1).trans (mul_one _)
  have he := (flux_energy_finite hs hl hc).1
  have h := flux_cut_energy_ae hs hsel hY hb (f := f)
    (fun _ _ => ⟨hl.choose,S,self_mem_nhdsWithin,hl.choose_spec⟩)
  refine (lintegral_mono_ae h).trans ((lintegral_mono_set hu).trans ?_)
  rw [lintegral_add_left' (he.const_mul 2),lintegral_const_mul'' _ he,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator hm.compl]
  exact add_le_add le_rfl (mul_le_mul_right (flux_cut_discard hsel hm hbad) _)

end RemovableSingularityLean.IntrinsicFlux
