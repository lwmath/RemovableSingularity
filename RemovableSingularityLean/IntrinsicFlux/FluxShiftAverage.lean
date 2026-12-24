/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftNormalize
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Weighted averages over one displacement interval

§5. After normalization the constant error integrates
over a set of measure one. The lower integral inequality for scalar
multiplication allows both the coefficient and the error to be infinite.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped Real ENNReal

theorem flux_shift_average {a C d : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    {h v : ℝ → ℝ≥0∞} (hv : Measurable v)
    (he : ∀ t ∈ Ioc 0 (2*π*r), a * h t ≤ v t + C*d) :
    a * ((∫⁻ t in Ioc (0 : ℝ) (2*π*r), h t) / ENNReal.ofReal r) ≤
      ENNReal.ofReal (2*π) * ((∫⁻ u in Ioc (0 : ℝ) 1, v (u*(2*π*r))) + C*d) := by
  rcases hr.eq_or_lt with heq | hr
  · subst r
    simp
  have hp := mul_pos (mul_pos two_pos Real.pi_pos) hr
  have hm : Measurable (fun u : ℝ => v (u*(2*π*r))) :=
    hv.comp (measurable_id.mul measurable_const)
  refine (mul_le_mul_right (flux_shift_normalize h hr.le) a).trans ?_
  rw [mul_left_comm a]
  refine mul_le_mul_right ?_ _
  calc
    _ ≤ ∫⁻ u in Ioc (0 : ℝ) 1, a * h (u*(2*π*r)) := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ u in Ioc (0 : ℝ) 1, v (u*(2*π*r)) + C*d := by
      refine setLIntegral_mono' measurableSet_Ioc fun u hu => he _ ?_
      exact ⟨mul_pos hu.1 hp,mul_le_of_le_one_left hp.le hu.2⟩
    _ = _ := by
      rw [lintegral_add_left hm,setLIntegral_const,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one,mul_one]

end RemovableSingularityLean.IntrinsicFlux
