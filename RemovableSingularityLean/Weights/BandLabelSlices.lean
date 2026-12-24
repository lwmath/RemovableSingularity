/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelGates
public import RemovableSingularityLean.Weights.BandSideContinuous
public import RemovableSingularityLean.Weights.BandSidePositive
public import RemovableSingularityLean.Weights.BandGateIntegrable

/-!
# Bias integration of the successive changes of one label
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric OrderedLine MeasureTheory
open scoped Topology

variable {s : Finset ℝ} {a m k : ℝ → ℝ} {y b θ T : ℝ}

theorem band_label_slices (ha : StrictMonoOn a s) (h0 : (0 : ℝ) ∈ s)
    (hz : a 0 = 0) (hy : y ∈ s) (hne : y ≠ 0)
    (hm : ∀ b ∈ s, 0 < m b) (hi : Integrable k) (θ : ℝ) (ht : 0 < T) :
    let h := 1 - |a y| / T
    let f := bandSideJump a m k θ y (bandSideBase s m y)
    let g := bandSideChange s a m k θ y
    let L := bandA k θ s 0 a m T (fun b => if b = y then (1:ℝ) else 0)
    Integrable L biasMeasure ∧
    (∫ u, L u ∂biasMeasure) =
    bandSlice 0 h f + ∑ b ∈ bandOpposite s y, bandSlice (bandMeeting a y b) h (g b) := by
  intro h f g L
  have haz : a y ≠ 0 := (ha.injOn.ne hy h0 hne).trans_eq hz
  have hf : Integrable (bandGate y 0 h f) biasMeasure :=
    band_gate_integrable (band_side_continuous hi haz (hm y hy)
      (band_side_base_pos hm h0 hne) θ) y 0 h
  have hg (b) (hb : b ∈ bandOpposite s y) :
      Integrable (bandGate y (bandMeeting a y b) h (g b)) biasMeasure := by
    have hp := band_side_prior_pos hm h0 hne b
    have hp' := add_pos hp (hm b (band_opposite_subset s y hb))
    exact band_gate_integrable ((band_side_continuous hi haz (hm y hy) hp' θ).sub
      (band_side_continuous hi haz (hm y hy) hp θ)) y _ h
  have he : L = (fun u => bandGate y 0 h f u +
      ∑ b ∈ bandOpposite s y, bandGate y (bandMeeting a y b) h (g b) u) :=
    funext fun u => band_label_gates ha h0 hz hy hne m k θ ht u
  rw [he]
  have hg' := integrable_finsetSum _ hg
  refine ⟨hf.add hg',?_⟩
  rw [integral_add hf hg',integral_finsetSum _ hg]
  exact congrArg₂ (· + ·) (band_gate_integral f y 0 h)
    (Finset.sum_congr rfl fun b _ => band_gate_integral (g b) y (bandMeeting a y b) h)

end RemovableSingularityLean.Weights
