/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRunningDerivative
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic entry time for a moving signed height

§6. Both bias denominators are positive constants.
The center is excluded from the logarithmic derivative.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {k : ℝ → ℝ} {B θ : ℝ}

theorem band_signed_entry {a : X → ℝ} (ha : a x ≠ 0) (hc : ContinuousAt a x)
    {D : X →L[ℝ] ℝ} (hd : HasFDerivAt (fun z => log |a z|) D x) (u : Bias) :
    ContinuousAt (fun z => entryTime 0 (a z) u) x ∧
      HasFDerivAt (fun z => log (entryTime 0 (a z) u)) D x := by
  obtain ⟨b,hb,he⟩ : ∃ b : ℝ, 0 < b ∧
      ∀ᶠ z in 𝓝 x, entryTime 0 (a z) u = |a z| / b := by
    rcases ha.lt_or_gt with h|h
    · refine ⟨u,bias_pos u,?_⟩
      filter_upwards [hc.eventually (Iio_mem_nhds h)] with z hz
      rw [entryTime,ite_eq_right (not_lt_of_ge (le_of_lt hz)),zero_sub,abs_of_neg hz]
    refine ⟨1 - (u : ℝ),sub_pos.mpr (bias_lt_one u),?_⟩
    filter_upwards [hc.eventually (Ioi_mem_nhds h)] with z hz
    rw [entryTime,ite_eq_left hz,sub_zero,abs_of_pos hz]
  refine ⟨(hc.abs.div_const b).congr (he.mono fun _ hz => hz.symm),?_⟩
  have hh := hd.sub (hasFDerivAt_const (log b) x)
  rw [sub_zero] at hh
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [he,hc.eventually_ne ha] with z hz hne
  rw [hz,log_div (abs_ne_zero.mpr hne) hb.ne']
  rfl

end RemovableSingularityLean.Weights
