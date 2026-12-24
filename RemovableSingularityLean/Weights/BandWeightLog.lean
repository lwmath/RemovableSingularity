/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandNormalize
public import RemovableSingularityLean.OrderedLine.Crossing
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# The log derivative of the normalized weight

§6. The normalizer is independent of the center.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem band_weight_log {U : Set E3} {W Φ : E3 → ℝ} {p : X → E3} {c : ℝ}
    {Z D : X →L[ℝ] ℝ} (hn : 0 < countNormalizer U W Φ c)
    (hw : ∀ᶠ z in 𝓝 x, 0 < W (p z))
    (hz : HasFDerivAt (fun z => log (W (p z))) Z x)
    (hd : HasFDerivAt (fun z => Φ (p z)) D x) :
    HasFDerivAt (fun z => log (countWeight U W Φ c (p z))) (Z + c • D) x := by
  refine ((hz.add (hd.const_mul c)).const_add (log (countNormalizer U W Φ c))).congr_of_eventuallyEq ?_
  filter_upwards [hw] with z h
  simp only [countWeight,countRaw,log_mul hn.ne' (mul_pos h (exp_pos _)).ne',
    log_mul h.ne' (exp_pos _).ne',log_exp,Pi.add_apply]

end RemovableSingularityLean.Weights
