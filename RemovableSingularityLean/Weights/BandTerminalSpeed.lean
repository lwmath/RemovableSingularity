/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrame
public import RemovableSingularityLean.OrderedLine.PerturbTerminal
import RemovableSingularityLean.Weights.BandLabels
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Speed of a terminal bias

§6. The bias derivative has the same coefficient on both sides
of the origin. Subtract the radial derivative from the logarithmic
physical height to obtain the relative height derivative.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real OrderedLine
open scoped Topology

variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3} {p n : E3 → E3}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T y : ℝ}

@[expose] noncomputable def bandTerminalBias (a : ℝ → E3 → ℝ) (T y : ℝ) (z : E3) : ℝ :=
  if 0 < y then 1 - a y z / T else (0 - a y z) / T

theorem band_terminal_bias_eq (hf : bandFrame S M δ i x p n s a)
    (hy : y ∈ terminalAtoms s 0 T) {u : Bias} (hu : entryTime 0 y u = T) :
    bandTerminalBias a T y x = (u : ℝ) := by
  obtain ⟨hy, hne, _⟩ := mem_terminalAtoms.mp hy
  obtain ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ := hf
  have ht := (entryTime_pos hne u).trans_eq hu
  rw [bandTerminalBias, ha y hy]
  rw [entryTime] at hu
  split
  next h =>
    rw [ite_eq_left h, sub_zero, div_eq_iff (sub_pos.mpr (bias_lt_one u)).ne'] at hu
    rw [hu, mul_div_cancel_left₀ _ ht.ne', sub_sub_cancel]
  next h =>
    rw [ite_eq_right h, div_eq_iff (bias_pos u).ne'] at hu
    rw [hu, mul_div_cancel_left₀ _ ht.ne']

theorem band_terminal_speed_eq (hS : embedded_surface S) (hx : 0 < ‖x‖)
    (hf : bandFrame S M δ i x p n s a) (hy : y ∈ terminalAtoms s 0 T) :
    bandRaise x (fderiv ℝ (bandTerminalBias a T y) x) =
      (-y / T) • (bandRaise x (bandHeightForm p a x y) - bandR S x) := by
  obtain ⟨hy, hne, _⟩ := mem_terminalAtoms.mp hy
  obtain ⟨hpx, hp, hm, he, hd, _, _, _, _, ha, _, hc, _⟩ := hf
  have h0 := (ha y hy).trans_ne hne
  have hnorm : 0 < ‖p x‖ := by rwa [hpx]
  have hn := hp.norm ℝ (norm_pos_iff.mp hnorm)
  have hr := ((hn.log hnorm.ne').differentiableAt one_ne_zero).hasFDerivAt
  have hR : bandRaise x (fderiv ℝ (fun z => log ‖p z‖) x) = bandR S x :=
    band_raise_surface hS hpx hm he hd (f := fun z => log ‖z‖) hr
  have ha' := ((hc y hy).1.differentiableAt one_ne_zero).hasFDerivAt
  have hh : bandHeightForm p a x y =
      y⁻¹ • fderiv ℝ (a y) x + fderiv ℝ (fun z => log ‖p z‖) x := by
    have hh := (ha'.log h0).add hr
    rw [ha y hy] at hh
    refine (hh.congr_of_eventuallyEq (f₁ := fun z => log (|a y z| * ‖p z‖)) ?_).fderiv
    filter_upwards [hn.continuousAt.eventually (lt_mem_nhds hnorm),
      ha'.continuousAt.eventually_ne h0] with z hz hz'
    rw [log_mul (abs_ne_zero.mpr hz') hz.ne', log_abs]
    rfl
  have hg : HasFDerivAt (bandTerminalBias a T y) ((-T⁻¹) • fderiv ℝ (a y) x) x := by
    refine ((ha'.const_mul (-T⁻¹)).const_add (if 0 < y then 1 else 0)).congr_of_eventuallyEq ?_
    refine Eventually.of_forall fun z => ?_
    dsimp only [bandTerminalBias]
    split <;> ring
  have hc' : -y / T * y⁻¹ = -T⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, neg_mul, mul_inv_cancel₀ hne, neg_mul, one_mul]
  rw [hg.fderiv, ← hR, hh, ← map_sub, add_sub_cancel_right,
    map_smul, map_smul, smul_smul, hc']

theorem band_terminal_speed (hS : embedded_surface S) (hx : 0 < ‖x‖)
    (hf : bandFrame S M δ i x p n s a) (hy : y ∈ terminalAtoms s 0 T) :
    ‖bandRaise x (fderiv ℝ (bandTerminalBias a T y) x)‖ ≤
      ‖bandRaise x (bandHeightForm p a x y) - bandR S x‖ := by
  rw [band_terminal_speed_eq hS hx hf hy, norm_smul]
  obtain ⟨_, hne, u, hu⟩ := mem_terminalAtoms.mp hy
  have ht := (entryTime_pos hne u).trans_eq hu
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos ht, div_le_one ht]
  exact band_entry_bound ht.le hu.le

end RemovableSingularityLean.Weights
