/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGateDerivative
public import RemovableSingularityLean.Weights.BandGateIntegrable
public import RemovableSingularityLean.Weights.BandSliceDerivative

/-!
# Differentiation of a clipped bias interval with its endpoint traces

§6. The interior term is the integral of the fixed-bias
derivative. The endpoint term accounts for the variation of the
indicator that this pointwise derivative does not see.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {U : Set E3} {x : E3} {f : E3 → ℝ → ℝ} {a b : E3 → ℝ} {A B : Form}

theorem band_gate_average (hU : U ∈ 𝓝 x) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 f.uncurry (U ×ˢ I₀))
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (y : ℝ)
    (hla : DifferentiableAt ℝ (bandClipBias (fun z => min (a z) (b z))) x)
    (hlb : DifferentiableAt ℝ (bandClipBias b) x) :
    let G := fun z u => bandGate y (a z) (b z) (f z) u
    let dG := fun u => fderiv ℝ (fun z => G z u) x
    (∀ᵐ u ∂biasMeasure, DifferentiableAt ℝ (fun z => G z u) x) ∧
      Integrable dG biasMeasure ∧
      HasFDerivAt (fun z => bandSlice (a z) (b z) (f z))
        ((∫ u, dG u ∂biasMeasure) + bandSliceTrace a b f x) x := by
  intro G dG
  let df := fun r => fderiv ℝ (fun z => f z r) x
  have hc' : ContinuousOn df I₀ :=
    (band_interval_fixed hU ho hc (band_clip_range a x) (band_clip_range b x)).1
  have hd := band_gate_derivative hU hc ha hb y
  have he : dG =ᵐ[biasMeasure] (fun u =>
      if a x < bandSideBias y u ∧ bandSideBias y u < b x then df (bandSideBias y u) else 0) :=
    hd.mono fun _ h => h.fderiv
  refine ⟨hd.mono (fun _ h => h.differentiableAt),
    (band_gate_integrable hc' y (a x) (b x)).congr he.symm,?_⟩
  have hi : (∫ u, dG u ∂biasMeasure) = bandSliceInterior a b f x :=
    (integral_congr_ae he).trans (band_gate_integral df y (a x) (b x))
  rw [hi]
  exact band_slice_derivative hU ho hc hla hlb

end RemovableSingularityLean.Weights
