/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTracedSum
public import RemovableSingularityLean.Weights.BandGateAverage

/-!
# Local identities for differentiating a label average with traces
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {x : E3} {s : Finset ℝ} {a w : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ T y b : ℝ}

theorem band_traced_congr {F G : E3 → Bias → ℝ} {H K : E3 → ℝ} {L : Form}
    (ht : bandTraced x G H L) (he : ∀ᶠ z in 𝓝 x, ∀ u, F z u = G z u) (he' : K =ᶠ[𝓝 x] H) :
    bandTraced x F K L := by
  have hv (u : Bias) : (fun z => F z u) =ᶠ[𝓝 x] (fun z => G z u) := he.mono fun _ h => h u
  have hd : (fun u => fderiv ℝ (fun z => F z u) x) =
      fun u => fderiv ℝ (fun z => G z u) x := funext fun u => (hv u).fderiv_eq
  refine ⟨ht.1.mono fun u h => h.congr_of_eventuallyEq (hv u),?_,?_⟩
  · rw [hd]
    exact ht.2.1
  · rw [hd]
    exact ht.2.2.congr_of_eventuallyEq he'

theorem band_traced_gate {l h : E3 → ℝ} {f : E3 → ℝ → ℝ}
    (hc : ∃ U ∈ 𝓝 x, IsOpen U ∧ ContDiffOn ℝ 1 f.uncurry (U ×ˢ I₀))
    (hl : ContinuousAt l x) (hh : ContinuousAt h x)
    (hla : DifferentiableAt ℝ (bandClipBias (fun z => min (l z) (h z))) x)
    (hlb : DifferentiableAt ℝ (bandClipBias h) x) (y : ℝ) :
    bandTraced x (fun z => bandGate y (l z) (h z) (f z))
      (fun z => bandSlice (l z) (h z) (f z)) (bandSliceTrace l h f x) := by
  obtain ⟨U,hU,ho,hf⟩ := hc
  exact band_gate_average hU ho hf hl hh y hla hlb

end RemovableSingularityLean.Weights
