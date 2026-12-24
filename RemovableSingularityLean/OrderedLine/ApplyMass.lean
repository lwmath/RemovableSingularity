/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbScaling
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weight bounds for the even density on a capped line

§6 and the appendix. Evenness centers the
scaled probability density exactly at L. The cap bounds the count
from above without any control of the sum of the masses.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x θ L J T : ℝ}

/-- The scaled kernel has mean L for every positive bandwidth. -/
theorem integral_scaledKernel_mul_id (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (-1) 1) (he : Function.Even k)
    (hone : ∫ t, k t = 1) (hJ : 0 < J) (L : ℝ) :
    (∫ v, scaledKernel k L J v * v) = L := by
  let g := scaledKernel k L J
  have hc : HasCompactSupport g := .of_support_subset_isCompact isCompact_Icc
    (scaledKernel_support hs hJ L)
  have hg : Continuous g := continuous_scaledKernel hk L J
  have hi : Integrable g := hg.integrable_of_hasCompactSupport hc
  have hj : Integrable (fun v => g v * v) :=
    (hg.mul continuous_id).integrable_of_hasCompactSupport hc.mul_right
  have hn : (∫ v, g v) = 1 := (integral_scaledKernel hJ k L).trans hone
  have href (v : ℝ) : g (2 * L - v) = g v := by
    unfold g scaledKernel
    rw [show (2 * L - v - L) / J = -((v - L) / J) by ring, he _]
  have hid := integral_sub_left_eq_self (fun v => g v * v) (volume : Measure ℝ) (2 * L)
  simp_rw [href, mul_sub] at hid
  rw [integral_sub (hi.mul_const _) hj, integral_mul_const, hn] at hid
  change (∫ v, g v * v) = L
  linarith only [hid]

/-- At every cutoff at most one, the count cannot exceed the shift. -/
theorem logAverage_le_of_cap (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s)
    (hθ : 0 < θ) (hT : 0 < T) (hT' : T ≤ 1) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ v, 0 ≤ k v) :
    logAverage hm hx hθ (WithTop.coe_pos.mpr hT) hk hs ≤ L := by
  unfold logAverage
  refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hθ.le ?_)
  refine integral_nonpos fun u => integral_nonpos fun v =>
    mul_nonpos_of_nonneg_of_nonpos (hp v) ?_
  rw [capLength_coe]
  exact log_nonpos (le_min (firstCrossing_pos hm hx hθ u v).le hT.le)
    ((min_le_right _ _).trans hT')

/-- Control the updated weight on a second set of atoms by that on the
original line. The upper mass bound and the cap lower bound are needed
only for the original line. -/
theorem crossingWeight_le_of_mass_bound {s' : Finset ℝ} {m' : ℝ → ℝ} {x' M c : ℝ}
    (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s)
    (hm' : ∀ z ∈ s', 0 < m' z) (hx' : x' ∈ s')
    (hθ : 0 < θ) (hT : 0 < T) (hT' : T ≤ 1) (hJ : 0 < J)
    (hk : Continuous k) (hs : Function.support k ⊆ Set.Icc (-1) 1) (he : Function.Even k)
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1)
    (hM : ∑ y ∈ s, m y ≤ M) (hcut : exp (-L + J) ≤ M * T ^ θ) (hc : 0 ≤ c) :
    let hg := continuous_scaledKernel hk L J
    let hgs := scaledKernel_support hs hJ L
    crossingWeight hm' hx' hθ (WithTop.coe_pos.mpr hT) hg hgs c ≤
      M ^ c * exp (c * L) * crossingWeight hm hx hθ (WithTop.coe_pos.mpr hT) hg hgs c := by
  intro hg hgs
  have hM' := (hm x hx).trans_le ((single_le_sum (fun y hy => (hm y hy).le) hx).trans hM)
  have hpos := scaledKernel_nonneg hp hJ L
  have hlow := neg_log_le_logAverage hm hx hθ (WithTop.coe_pos.mpr hT) hg hgs hpos
    ((integral_scaledKernel hJ k L).trans hone) (integral_scaledKernel_mul_id hk hs he hone hJ L)
    hM (by
      intro t ht
      rw [← WithTop.coe_eq_coe.mp ht]
      exact hcut)
  have hhigh := logAverage_le_of_cap hm' hx' hθ hT hT' hg hgs hpos
  unfold crossingWeight
  rw [rpow_def_of_pos hM', ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hlow hc, mul_le_mul_of_nonneg_left hhigh hc]

end RemovableSingularityLean.OrderedLine
