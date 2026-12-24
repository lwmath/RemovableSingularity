/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSwitchDrop
public import RemovableSingularityLean.Weights.BandFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The quadratic factor at an exchange of two entries

§6. The bias density gives the factor two. Estimate
the difference of the two gradients before summing over pairs.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {b : ℝ × ℝ}

@[expose] noncomputable def bandSwitchFactor (P : Bilin) (Y : ℝ → E3) (b : ℝ × ℝ) : ℝ :=
  let u := (0 - b.2) / (b.1 - b.2)
  let v := Y b.1 - Y b.2
  2 * u * (1-u) * P v v

theorem band_switch_factor (hd : 0 < d) (hD : 0 ≤ D)
    (hP : ∀ v, 0 ≤ P v v ∧ P v v ≤ D * ‖v‖ ^ 2)
    (hy : ∀ y ∈ s, y ≠ 0 → d * ‖Y y‖ ≤ A)
    (hb : b ∈ switchPairs s 0 T) :
    0 ≤ bandSwitchFactor P Y b ∧ bandSwitchFactor P Y b ≤ 4 * D * A^2 / d^2 := by
  obtain ⟨hb',hp,hn,hu,_⟩ := Finset.mem_filter.mp hb
  obtain ⟨hp',hn'⟩ := Finset.mem_product.mp hb'
  let u := (0 - b.2) / (b.1 - b.2)
  let v := Y b.1 - Y b.2
  have ha := hy b.1 hp' hp.ne'
  have hb₀ := hy b.2 hn' hn.ne
  have hh : d * ‖v‖ ≤ 2 * A := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hd.le).trans ?_
    linarith only [ha,hb₀]
  have hs := pow_le_pow_left₀ (mul_nonneg hd.le (norm_nonneg v)) hh 2
  have h₀ : 0 < u := lt_trans (by norm_num : (0:ℝ) < 1/4) hu.1
  have h₁ : 0 < 1-u := sub_pos.mpr (hu.2.trans (by norm_num : (3:ℝ)/4 < 1))
  have hl : 2 * u * (1-u) ≤ 1 := by linarith only [sq_nonneg (2*u-1)]
  refine ⟨mul_nonneg (by positivity : 0 ≤ 2 * u * (1-u)) (hP v).1,?_⟩
  refine (mul_le_of_le_one_left (hP v).1 hl).trans ((hP v).2.trans ?_)
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs hD]

end RemovableSingularityLean.Weights
