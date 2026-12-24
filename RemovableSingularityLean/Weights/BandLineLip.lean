/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLineTail
public import RemovableSingularityLean.Weights.BandTiltLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The same-side estimate in vertical coordinates

§6. The orientation of the counting frame is arbitrary.
The two constant tails are used only for the full-line bound. The
extension agrees with the actual field on both active portions.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real OrderedLine LocalGeometry OneSidedCurvature RemovalCriteria

private theorem band_line_log {a b t u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht' : |t-a| ≤ 1/4*a) (hu' : |u-b| ≤ 1/4*b)
    (h : |(u-t)-(b-a)| ≤ 1/4*|b-a|) :
    |log (t/u)| ≤ 3 * |log (a/b)| := by
  rcases le_total a b with hab|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
    have htu : t ≤ u := by linarith only [hab,(abs_le.mp h).1]
    have H := band_tilt_log ha hab htu (by norm_num : (1:ℝ)/4 ≤ 1/2) ht' h
    rwa [show t/u = (u/t)⁻¹ by rw [inv_div],show a/b = (b/a)⁻¹ by rw [inv_div],
      log_inv,log_inv,abs_neg,abs_neg]
  have h' : |(t-u)-(a-b)| ≤ 1/4*(a-b) := by
    rw [show t-u-(a-b) = -(u-t-(b-a)) by ring,abs_neg]
    rwa [abs_sub_comm b a,abs_of_nonneg (sub_nonneg.mpr hab)] at h
  have hut : u ≤ t := by linarith only [hab,(abs_le.mp h').1]
  exact band_tilt_log hb hab hut (by norm_num : (1:ℝ)/4 ≤ 1/2) hu' h'

theorem band_line_lip {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
    {p n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {A C σ r : ℝ}
    (hf : bandFrame S M δ i x p n s a) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hσ : |σ| = 1) {V : Set ℝ} (hr : r ∈ V) {g : ℝ → ℝ}
    (h0 : g r = 0) (hm : StrictMonoOn g V)
    (hg : ∀ y ∈ V, ∀ z ∈ V, |(g z-g y)-(z-y)| ≤ 1/4*|z-y|) :
    let T := bandLength (δ (i+1)*M)
    let d := relativeCurvatureRadius S x
    let Y := fun v => bandRaise x (bandHeightForm p a x v)
    (∀ y ∈ V, |g y| ≤ T → σ*g y ∈ s) →
    (∀ v ∈ s, v ≠ 0 → d * ‖Y v‖ ≤ A) →
    (∀ v ∈ s, ∀ w ∈ s, 0 < v*w → |v| < |w| →
      d * ‖Y w - Y v‖ ≤ C * min 1 |log (|v|/|w|)|) →
    ∃ Z : ℝ → E3, (∀ y ∈ V, y ≠ r → |g y| ≤ T → Z y = Y (σ*g y)) ∧
      (∀ y, d * ‖Z y‖ ≤ A) ∧
      ∀ y ∈ V, ∀ z ∈ V, (r < y ∧ r < z) ∨ (y < r ∧ z < r) →
        d * ‖Z y - Z z‖ ≤ 3*C * |log (|y-r| / |z-r|)| := by
  intro T d Y hmem hY hLip
  have H := band_line_field hf hA hC hY hLip
  obtain ⟨P,hP,hP',hP''⟩ := H σ hσ
  obtain ⟨N,hN,hN',hN''⟩ := H (-σ) (by rwa [abs_neg])
  let Z := fun y => if r < y then P (g y) else N (-g y)
  have hp (y) (hy : y ∈ V) (h : r < y) : 0 < g y := h0 ▸ hm hr hy h
  have hn (y) (hy : y ∈ V) (h : y < r) : g y < 0 := h0 ▸ hm hy hr h
  have hh (y) (hy : y ∈ V) : σ*g y ∈ s ∨ T < |g y| := or_iff_not_imp_right.mpr
    fun h => hmem _ hy (not_lt.mp h)
  have he (y) (hy : y ∈ V) : |g y - (y-r)| ≤ 1/4 * |y-r| := by
    simpa only [h0,sub_zero] using hg r hr y hy
  refine ⟨Z,?_,fun y => ?_,?_⟩
  · intro y hy hry hT
    unfold Z
    split
    · exact hP _ (hp _ hy (by assumption)) (hmem _ hy hT)
    rw [hN _ (neg_pos.mpr (hn y hy (lt_of_le_of_ne (by linarith) hry))) (by
      rw [neg_mul_neg];exact hmem _ hy hT),neg_mul_neg]
  · unfold Z
    split
    · exact hP' _
    exact hN' _
  intro y hy z hz hside
  have hy' := he y hy
  have hz' := he z hz
  have hgy := hh y hy
  have hgz := hh z hz
  have hgap := hg y hy z hz
  rcases hside with ⟨hy₀,hz₀⟩|⟨hy₀,hz₀⟩
  · have h₁ := hp y hy hy₀
    have h₂ := hp z hz hz₀
    rw [abs_of_pos h₁] at hgy
    rw [abs_of_pos h₂] at hgz
    rw [abs_of_pos (sub_pos.mpr hy₀)] at hy'
    rw [abs_of_pos (sub_pos.mpr hz₀)] at hz'
    unfold Z
    rw [ite_eq_left hy₀,ite_eq_left hz₀,abs_of_pos (sub_pos.mpr hy₀),abs_of_pos (sub_pos.mpr hz₀),
      norm_sub_rev,mul_comm 3 C,mul_assoc]
    refine (hP'' _ _ h₁ h₂ hgy hgz).trans (mul_le_mul_of_nonneg_left
      (band_line_log (sub_pos.mpr hy₀) (sub_pos.mpr hz₀) hy' hz' ?_) hC)
    rwa [sub_sub_sub_cancel_right]
  have h₁ := hn y hy hy₀
  have h₂ := hn z hz hz₀
  rw [abs_of_neg h₁] at hgy
  rw [abs_of_neg h₂] at hgz
  rw [abs_of_neg (sub_neg.mpr hy₀)] at hy'
  rw [abs_of_neg (sub_neg.mpr hz₀)] at hz'
  unfold Z
  rw [ite_eq_right hy₀.not_gt,ite_eq_right hz₀.not_gt,abs_of_neg (sub_neg.mpr hy₀),
    abs_of_neg (sub_neg.mpr hz₀),norm_sub_rev,mul_comm 3 C,mul_assoc]
  refine (hN'' _ _ (neg_pos.mpr h₁) (neg_pos.mpr h₂) (by rwa [neg_mul_neg])
    (by rwa [neg_mul_neg])).trans (mul_le_mul_of_nonneg_left
      (band_line_log (neg_pos.mpr (sub_neg.mpr hy₀)) (neg_pos.mpr (sub_neg.mpr hz₀))
        ?_ ?_ ?_) hC)
  · rwa [neg_sub_neg,abs_sub_comm]
  · rwa [neg_sub_neg,abs_sub_comm]
  · rw [neg_sub_neg,neg_sub_neg,sub_sub_sub_cancel_right]
    exact hg z hz y hy

end RemovableSingularityLean.Weights
