/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The two sides of a transverse level crossing

§5. In the oriented angular coordinate the
secant slope extends continuously to the derivative at the crossing.
Their ratio stays positive, including at the crossing itself.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Filter Topology

theorem flux_level_side {τ : ℝ → ℝ} {θ ε l r : ℝ}
    (hτ : ContDiffAt ℝ 1 τ θ) (hd : deriv τ θ ≠ 0)
    (hε : ε = 1 ∨ ε = -1) (hr : l + τ θ = r) :
    ∀ᶠ u in 𝓝 (0 : ℝ), (r < l + τ (θ + ε*u) ↔ 0 < (ε * deriv τ θ) * u) ∧
      (l + τ (θ + ε*u) < r ↔ (ε * deriv τ θ) * u < 0) := by
  let F := fun u => l + τ (θ + ε*u)
  let b := ε * deriv τ θ
  have hb : b ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> simp) hd
  have hr' : F 0 = r := by simpa only [F,mul_zero,add_zero] using hr
  have ha : HasDerivAt (fun u => θ + ε*u) ε 0 :=
    (hasDerivAt_const_mul ε).const_add θ
  have hF : HasDerivAt F b 0 := by
    unfold b
    rw [mul_comm]
    exact ((hτ.differentiableAt one_ne_zero).hasDerivAt.comp_of_eq 0 ha
      (by rw [mul_zero,add_zero])).const_add l
  have hc : ContinuousAt (fun u => dslope F 0 u / b) 0 :=
    (continuousAt_dslope_same.mpr hF.differentiableAt).div_const b
  have hp : 0 < dslope F 0 0 / b := by
    rw [dslope_same,hF.deriv,div_self hb]
    exact one_pos
  filter_upwards [hc.eventually (lt_mem_nhds hp)] with u hu
  have he : F u - r = dslope F 0 u / b * (b*u) := by
    rw [← hr',← sub_smul_dslope,sub_zero,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ hb,mul_comm]
  change (r < F u ↔ 0 < b*u) ∧ (F u < r ↔ b*u < 0)
  constructor
  · rw [← sub_pos,he,mul_pos_iff_of_pos_left hu]
  · rw [← sub_neg,he]
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (b := b*u) (c := 0) hu)

end RemovableSingularityLean.IntrinsicFlux
