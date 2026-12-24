/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSameLabels
public import RemovableSingularityLean.Weights.BandTiltScale
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# The field on a fixed vertical line of the cube

§6. Keep the vertical coordinates independent of the atom.
Only the map to signed normal heights and the field depend on the center.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real LocalGeometry OneSidedCurvature RemovalCriteria

variable {S : Set E3} {x c e : E3} {a p t q : ℝ} {u : Fin 3 → ℝ}
  {F : Set ℝ} {r : ℝ} {f τ : ℝ → ℝ}

theorem band_line_pullback (hc : 0 < ‖c‖) (hx : 0 < ‖x‖)
    (hp : 0 < p) (hsmall : 2*exp 1*p ≤ 1/2)
    (hxc : bandCube p t u x = bandCube p t u c) (ha : 0 < a)
    (hr : r ∈ F) (hf : StrictMonoOn f F) (ht : StrictMonoOn τ F) (ht₀ : τ r = 0)
    (hq : 2*q + 4*exp 1*p ≤ 1/4)
    (hgap : ∀ i ∈ F, ∀ j ∈ F, i < j →
      |(τ j-τ i)-(f j-f i)| ≤ q*(f j-f i)) :
    let z := fun i => a*f i/‖c‖
    let V := z '' F
    let g := fun y => a*τ (Function.invFunOn z F y)/‖x‖
    StrictMonoOn z F ∧ (∀ i ∈ F, g (z i) = a*τ i/‖x‖) ∧ g (z r) = 0 ∧
      StrictMonoOn g V ∧
      ∀ y ∈ V, ∀ v ∈ V, |(g v-g y)-(v-y)| ≤ 1/4*|v-y| := by
  intro z V g
  have hz : StrictMonoOn z F := fun _ hi _ hj hij =>
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hf hi hj hij) ha) hc
  have he (i) (hi : i ∈ F) : g (z i) = a*τ i/‖x‖ := by
    unfold g
    rw [hz.injOn.leftInvOn_invFunOn hi]
  have hg : StrictMonoOn g V := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ h
    rw [he i hi,he j hj]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (ht hi hj ((hz.lt_iff_lt hi hj).mp h)) ha) hx
  have H (i) (hi : i ∈ F) (j) (hj : j ∈ F) (hij : i < j) :
      |(g (z j)-g (z i))-(z j-z i)| ≤ 1/4*|z j-z i| := by
    have H' := hgap i hi j hj hij
    have hd : 0 < f j-f i := sub_pos.mpr (hf hi hj hij)
    have H₀ := band_tilt_scale (a := a) (q := q) (τ := τ j-τ i) (z := f j-f i)
      hc hp hsmall hxc (by rwa [abs_of_pos hd])
    rw [he i hi,he j hj]
    unfold z
    rw [← sub_div,← mul_sub,← sub_div,← mul_sub]
    exact H₀.trans (mul_le_mul_of_nonneg_right hq (abs_nonneg _))
  refine ⟨hz,he,by rw [he r hr,ht₀,mul_zero,zero_div],hg,?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact H i hi j hj hij
  · simp
  rw [show g (z j) - g (z i) - (z j-z i) = -(g (z i)-g (z j)-(z i-z j)) by abel,
    abs_neg,abs_sub_comm (z j)]
  exact H j hj i hi hji

theorem band_line_normal_label {M σ : ℝ} {δ : ℕ → ℝ} {l : ℕ}
    {P n : E3 → E3} {s : Finset ℝ} {h : ℝ → E3 → ℝ}
    (hf : bandFrame S M δ l x P n s h) (hx : 0 < ‖x‖)
    (hσ : |σ| = 1) (hn : e = σ • n x)
    (hh : ∀ i ∈ F, x + (a*τ i) • e ∈ S) (z g : ℝ → ℝ)
    (hg : ∀ i ∈ F, g (z i) = a*τ i/‖x‖) :
    ∀ y ∈ z '' F, |g y| ≤ bandLength (δ (l+1)*M) → σ*g y ∈ s := by
  rintro _ ⟨i,hi,rfl⟩ hy
  rw [hf.2.2.2.2.2.2.2.2.1,hf.1]
  refine ⟨by rwa [abs_mul,hσ,one_mul],?_⟩
  rw [bandPoint,hg i hi,mul_assoc,div_mul_cancel₀ _ hx.ne',mul_comm σ,mul_smul,← hn]
  exact hh i hi

end RemovableSingularityLean.Weights
