/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTraceChange

/-!
# Collecting the terminal contribution before the strict meetings
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {U : Set E3} {x : E3} {f : E3 → ℝ → ℝ} {a b : E3 → ℝ} {A B : Form}

theorem band_trace_expand {s : Finset ℝ} {l : ℝ → E3 → ℝ} {g : ℝ → E3 → ℝ → ℝ}
    (hb : ContinuousAt b x) (hl : ∀ c ∈ s, ContinuousAt (l c) x)
    (hd : DifferentiableAt ℝ (bandClipBias b) x)
    (hr : ∀ c ∈ s, DifferentiableAt ℝ
      (bandClipBias (fun z => min (l c z) (b z))) x) (f : E3 → ℝ → ℝ) :
    bandSliceTrace (fun _ => 0) b f x + (∑ c ∈ s, bandSliceTrace (l c) b (g c) x) =
      (2:ℝ) • ((f x (b x) + ∑ c ∈ s with l c x < b x, g c x (b x)) •
        fderiv ℝ (bandClipBias b) x -
        ∑ c ∈ s with l c x < b x, g c x (l c x) • fderiv ℝ (bandClipBias (l c)) x) := by
  have he : (∑ c ∈ s, bandSliceTrace (l c) b (g c) x) =
      ∑ c ∈ s with l c x < b x, (2:ℝ) •
        (g c x (b x) • fderiv ℝ (bandClipBias b) x -
          g c x (l c x) • fderiv ℝ (bandClipBias (l c)) x) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun c hc => band_trace_change (hl c hc) hb (hr c hc) hd (g c)
  rw [band_trace_initial hb,he,← Finset.smul_sum,Finset.sum_sub_distrib,
    ← Finset.sum_smul,← smul_add,← add_sub_assoc,← add_smul]

end RemovableSingularityLean.Weights
