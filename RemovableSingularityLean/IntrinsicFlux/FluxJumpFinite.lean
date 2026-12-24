/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowFan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Finiteness of the angular jump integral at one center

§5. A nonzero terminal value forces the terminal time
into a compact subinterval of the flow strip. There the initial offset
bounds the denominator from below and the angular derivative is continuous.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory OneSidedCurvature
open scoped Real

local notation "Q" => ℝ × ℝ

theorem flux_jump_finite {S : Set E3} {A : Q → E3 × E3} {T : ℝ → ℝ} {s f : E3 → ℝ}
    {d δ l : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hl : 0 < l)
    (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (hf : ContinuousOn f S)
    (ht : ∀ θ ∈ Ioc (-π) π, T θ ∈ Ioo 0 (2*d) ∧ s (A (T θ,θ)).1 = l + T θ ∧
      (f (A (T θ,θ)).1 ≠ 0 → s (A (T θ,θ)).1 ≤ 5/4*d)) :
    let X := fun q => (A q).1
    (∫⁻ θ in Ioc (-π) π, ENNReal.ofReal
      (f (X (T θ,θ)) ^ 2 / s (X (T θ,θ)) * ‖fderiv ℝ X (T θ,θ) (0,1)‖)) < ⊤ := by
  intro X
  let K := Icc 0 (5/4*d) ×ˢ Icc (-π) π
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hstrip (q : Q) (hq : q ∈ K) : q.1 ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans_le hq.1.1, hq.1.2.trans_lt (by linarith only [hd])⟩
  have hX (q : Q) (hq : q ∈ K) : ContDiffAt ℝ 1 X q := (hA.position (hstrip q hq) q.2).1
  have hXS : MapsTo X K S := fun q hq => (hA _ (hstrip q hq) q.2).1.1
  have hF : ContinuousOn (f ∘ X) K :=
    hf.comp (fun q hq => (hX q hq).continuousAt.continuousWithinAt) hXS
  have hj : ContinuousOn (fun q => ‖fderiv ℝ X q (0,1)‖) K := fun q hq =>
    (((hX q hq).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).norm.continuousWithinAt
  let w := fun q => f (X q) ^ 2 / l * ‖fderiv ℝ X q (0,1)‖
  have hw : ContinuousOn w K := ((hF.pow 2).div_const l).mul hj
  obtain ⟨B,hB⟩ := hK.bddAbove_image hw
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal B) measurableSet_Ioc ?_).trans_lt ?_
  · intro θ hθ
    obtain ⟨hT,hs,hb⟩ := ht θ hθ
    by_cases hz : f (X (T θ,θ)) = 0
    · simp [hz]
    have hq : (T θ,θ) ∈ K := ⟨⟨hT.1.le, by linarith only [hs,hb hz,hl]⟩, hθ.1.le, hθ.2⟩
    have hlow : l ≤ s (X (T θ,θ)) := (le_add_of_nonneg_right hT.1.le).trans_eq hs.symm
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) hl hlow)
      (norm_nonneg _)).trans (hB (mem_image_of_mem w hq))
  rw [setLIntegral_const, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end RemovableSingularityLean.IntrinsicFlux
