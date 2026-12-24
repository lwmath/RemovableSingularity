/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing polynomial area growth at small scales

§4. In the variable x = ρ^(-1/2), exponential growth dominates
the real power x^(2(b+2)). The extra two powers of ρ leave the area
factor at the original scale.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology

theorem tube_slab_polynomial {c a C H : ℝ} (hc : 0 < c) (ha : 0 < a) (hC : 0 < C)
    (hH : 0 < H) (b : ℝ) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ρ ∈ Ioc (0 : ℝ) δ, H * ρ ∈ Ioc (0 : ℝ) a ∧
      C * ρ ^ (-b) ≤ ρ ^ 2 * Real.exp (c / Real.sqrt (H * ρ)) := by
  have hlim := (tendsto_exp_mul_div_rpow_atTop (2 * (b + 2)) (c / Real.sqrt H)
    (by positivity)).comp (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : ℝ) < 0))
  obtain ⟨d,hd,hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hlim.atTop_div_const hC).eventually (eventually_ge_atTop 1))
  refine ⟨min 1 (min (a / H) d),⟨lt_min zero_lt_one (lt_min (div_pos ha hH) hd),min_le_left _ _⟩,?_⟩
  intro ρ hρ
  have hρ' := hρ.1
  obtain ⟨hsmall,hstep⟩ := le_min_iff.mp (hρ.2.trans (min_le_right _ _))
  refine ⟨⟨mul_pos hH hρ',(le_div_iff₀' hH).mp hsmall⟩,?_⟩
  have h := hbound (show ρ ∈ Ioc (0 : ℝ) d from ⟨hρ',hstep⟩)
  change 1 ≤ Real.exp (c / Real.sqrt H * ρ ^ (-(1 / 2 : ℝ))) /
    (ρ ^ (-(1 / 2 : ℝ))) ^ (2 * (b + 2)) / C at h
  rw [one_le_div hC,← Real.rpow_mul hρ'.le,
    show -(1 / 2 : ℝ) * (2 * (b + 2)) = -b - 2 by ring,le_div_iff₀ (by positivity),
    Real.rpow_sub hρ',Real.rpow_two,← mul_div_assoc,div_le_iff₀' (by positivity),
    Real.rpow_neg hρ'.le (1 / 2),← Real.sqrt_eq_rpow,← div_eq_mul_inv,div_div,
    ← Real.sqrt_mul hH.le] at h
  exact h

end RemovableSingularityLean.OneSidedCurvature
