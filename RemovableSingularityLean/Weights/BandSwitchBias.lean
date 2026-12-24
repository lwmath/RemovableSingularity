/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrame
public import RemovableSingularityLean.OrderedLine.PerturbAxes
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Differential of the bias at a switch

§6. Express the bias as the sigmoid of the difference
of the logarithmic physical heights. The common radial scale cancels
in the ratio of these heights.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real OrderedLine
open scoped Topology

theorem band_switch_bias {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
    {p n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ} {b : ℝ × ℝ}
    (hx : 0 < ‖x‖) (hf : bandFrame S M δ i x p n s a) (hb : b ∈ switchPairs s 0 T) :
    let u := (0 - b.2) / (b.1 - b.2)
    HasFDerivAt (fun z => (0 - a b.2 z) / (a b.1 z - a b.2 z))
      ((u * (1-u)) • (bandHeightForm p a x b.2 - bandHeightForm p a x b.1)) x := by
  intro u
  obtain ⟨hpx, hp, _, _, _, _, _, _, _, ha, _, hc, _⟩ := hf
  obtain ⟨hbs, h₁, h₂, _⟩ := Finset.mem_filter.mp hb
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hbs
  have hr : 0 < ‖p x‖ := by rwa [hpx]
  have hn := hp.norm ℝ (norm_pos_iff.mp hr)
  let H := fun y z => log (|a y z| * ‖p z‖)
  have hd (y : ℝ) (hy : y ∈ s) (h0 : y ≠ 0) :
      HasFDerivAt (H y) (bandHeightForm p a x y) x := by
    have hne := (ha y hy).trans_ne h0
    exact ((((hc y hy).1.abs hne).mul hn).log
      (mul_ne_zero (abs_ne_zero.mpr hne) hr.ne')).differentiableAt one_ne_zero |>.hasFDerivAt
  have he : ∀ᶠ z in 𝓝 x,
      sigmoid (H b.2 z - H b.1 z) = (0 - a b.2 z) / (a b.1 z - a b.2 z) := by
    have hx₁ : 0 < a b.1 x := by rwa [ha _ hb₁]
    have hx₂ : a b.2 x < 0 := by rwa [ha _ hb₂]
    filter_upwards [hn.continuousAt.eventually (lt_mem_nhds hr),
      (hc _ hb₁).1.continuousAt.eventually (lt_mem_nhds hx₁),
      (hc _ hb₂).1.continuousAt.eventually (gt_mem_nhds hx₂)] with z hz hz₁ hz₂
    dsimp only [H]
    rw [sigmoid_def, neg_sub, exp_sub, abs_of_pos hz₁, abs_of_neg hz₂,
      exp_log (mul_pos hz₁ hz), exp_log (mul_pos (neg_pos.mpr hz₂) hz),
      mul_div_mul_right _ _ hz.ne', one_add_div (neg_ne_zero.mpr hz₂.ne),
      inv_div, add_comm, ← sub_eq_add_neg, zero_sub]
  have hu : sigmoid (H b.2 x - H b.1 x) = u := by
    rw [he.self_of_nhds, ha _ hb₁, ha _ hb₂]
  have h := (hasDerivAt_sigmoid (H b.2 x - H b.1 x)).comp_hasFDerivAt x
    ((hd _ hb₂ h₂.ne).sub (hd _ hb₁ h₁.ne'))
  rw [hu] at h
  exact h.congr_of_eventuallyEq (he.mono fun _ hz => hz.symm)

end RemovableSingularityLean.Weights
