/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSwitchFactor
public import RemovableSingularityLean.OrderedLine.PerturbScaling
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Positivity

/-!
# The sign and total cost of interior exchanges

§6. Apply the mass rectangle estimate separately to
the scaled kernel and the absolute value of its derivative. Only
the former gives the nonnegative contribution.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {b : ℝ × ℝ}

theorem band_switch_sum (hm : ∀ z ∈ s, 0 < m z) (hx : (0:ℝ) ∈ s) (hθ : 0 < θ)
    (hd : 0 < d) (hD : 0 ≤ D)
    (hP : ∀ v, 0 ≤ P v v ∧ P v v ≤ D * ‖v‖ ^ 2)
    (hy : ∀ y ∈ s, y ≠ 0 → d * ‖Y y‖ ≤ A)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hJ : 0 < J) (L T : ℝ) :
    let g := scaledKernel k L J
    let U := fun b => bandSwitchFactor P Y b * switchRectangle s m g θ b
    let R := fun b => bandSwitchFactor P Y b * switchRectangle s m (deriv g) θ b
    (∀ b ∈ switchPairs s 0 T, 0 ≤ U b) ∧
      (∑ b ∈ switchPairs s 0 T, U b) ≤ 4 * D * A^2 / d^2 ∧
      (∑ b ∈ switchPairs s 0 T, |R b|) ≤ 4 * D * A^2 / d^2 * ((∫ v, |deriv k v|) / J) := by
  intro g U R
  have hc : ContDiff ℝ 1 g := contDiff_scaledKernel hk L J
  have hsup : HasCompactSupport g := .of_support_subset_isCompact isCompact_Icc
    (scaledKernel_support hs hJ L)
  have hi : Integrable g := hc.continuous.integrable_of_hasCompactSupport hsup
  have hi' : Integrable (deriv g) :=
    (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsup.deriv
  have hp := scaledKernel_nonneg hn hJ L
  have hb (b) (h : b ∈ switchPairs s 0 T) := band_switch_factor hd hD hP hy h
  have hpos (b) : 0 ≤ switchRectangle s m g θ b :=
    integral_nonneg fun _ => integral_nonneg fun _ => div_nonneg (hp _) (sq_nonneg _)
  let C := 4 * D * A^2 / d^2
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨fun b h => mul_nonneg (hb b h).1 (hpos b),?_,?_⟩
  · have hh := sum_switchRectangle_le hm hx hθ T hi hp
    rw [show (∫ v, g v) = 1 from (integral_scaledKernel hJ k L).trans hone] at hh
    refine le_trans ?_ (mul_le_of_le_one_right hC hh)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b h => mul_le_mul_of_nonneg_right (hb b h).2 (hpos b)
  rw [← integral_abs_deriv_scaledKernel hJ hk L]
  have hh := sum_switchRectangle_le hm hx hθ T hi'.abs (fun v => abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hC)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b h => ?_
  unfold R
  rw [abs_mul,abs_of_nonneg (hb b h).1]
  exact mul_le_mul (hb b h).2 (band_switch_abs hm hx h hi' θ) (abs_nonneg _) hC

end RemovableSingularityLean.Weights
