/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandExponent
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterating the projected gradient in a single measure

§7. The sequence r measures the fields in the fixed
measure ν at level j. The initial gradient and the entering height
fields pay for the change of norm once. There is only one further
comparison, on exit. The losses due to the operator accumulate over
N c, not over N alone.
-/

public section

namespace RemovableSingularityLean.Weights

open Real

variable {α β c ζ A η B e ρ m ξ C : ℝ} {j N : ℕ} {r : ℕ → ℝ}

/-- Choose the profile slope before the terminal exponent. Then choose
the operator tolerance using only the bound for N c. -/
theorem band_moment_z_tolerance (ha : 0 < α) (hb : α < β) (hA : 0 ≤ A) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∀ {ϑ : ℝ}, 0 < ϑ → ϑ < α →
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ {N : ℕ} {c : ℝ}, N*c ≤ log (2*α/ϑ) →
      2*A*η + ζ*(N*c) ≤ log (((α+β)/2)/α) := by
  let t := log (((α+β)/2)/α)
  have ht : 0 < t := log_pos ((one_lt_div ha).mpr (by linarith only [hb]))
  refine ⟨t / (4*A+1),by positivity,?_⟩
  intro η hη ϑ hϑ hϑ'
  have hL : 0 < log (2*α/ϑ) := log_pos ((one_lt_div hϑ).mpr (by linarith only [ha,hϑ']))
  refine ⟨t / 2 / log (2*α/ϑ),by positivity,?_⟩
  intro N c hN
  have h₁ := (le_div_iff₀ (by positivity : 0 < 4*A+1)).mp hη.2
  have h₂ := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ t / 2 / log (2*α/ϑ))
  rw [div_mul_cancel₀ _ hL.ne'] at h₂
  change 2*A*η + t/2/log (2*α/ϑ)*(N*c) ≤ t
  linarith only [h₁,h₂,hη.1]

theorem band_moment_z_iterate (ha : 0 < α) (hc : 0 ≤ c) (hu : c < 1)
    (hζ : 0 ≤ ζ) (hA : 0 ≤ A) (hη : 0 < η) (he : 0 ≤ e) (hρ : 0 ≤ ρ)
    (hj : j ≤ N) (hr : ∀ i ≤ j, 0 ≤ r i)
    (h₀ : r 0 ≤ exp (A*η) * e)
    (hstep : ∀ i < j, r (i+1) ≤ (1+c*ζ)*r i +
      c*bandExponent α c i * (exp (A*η) * √B) + c*ρ) :
    ∀ i ≤ j, exp (A*η) * r i ≤ exp (2*A*η + ζ*(N*c)) * (α*√B + e + N*c*ρ) := by
  let L := exp (A*η)
  have hL : 0 < L := exp_pos _
  have hL' : 1 ≤ L := one_le_exp_iff.mpr (mul_nonneg hA hη.le)
  let H := fun i => r i + bandExponent α c i * (L * √B)
  have hp (i : ℕ) : 0 ≤ bandExponent α c i * (L * √B) :=
    mul_nonneg (mul_pos ha (pow_pos (sub_pos.mpr hu) _)).le (by positivity)
  have hrec (i : ℕ) (hi : i < j) : H (i+1) ≤ exp (c*ζ) * H i + c*ρ := by
    have hexp : 1 + c*ζ ≤ exp (c*ζ) := by rw [add_comm]; exact add_one_le_exp _
    have h₁ := mul_le_mul_of_nonneg_right hexp (hr i hi.le)
    have h₂ := le_mul_of_one_le_left (hp i) (one_le_exp_iff.mpr (mul_nonneg hc hζ))
    unfold H
    rw [band_exponent_step]
    have hs : r (i+1) ≤ (1+c*ζ)*r i + c*bandExponent α c i * (L * √B) + c*ρ := hstep i hi
    linarith only [hs,h₁,h₂]
  have hsum (i : ℕ) (hi : i ≤ j) :
      H i ≤ exp (ζ*(i*c)) * (L * (α*√B + e) + i*c*ρ) := by
    induction i with
    | zero =>
      simp only [H,bandExponent,pow_zero,mul_one,Nat.cast_zero,zero_mul,mul_zero,
        exp_zero,one_mul,add_zero]
      have h : r 0 ≤ L * e := h₀
      linarith only [h]
    | succ i ih =>
      have h₁ : 1 ≤ exp (ζ*((i:ℝ)+1)*c) := one_le_exp_iff.mpr (by positivity)
      refine (hrec i hi).trans ?_
      rw [Nat.cast_succ,← mul_assoc ζ,show L * (α*√B + e) + (↑i + 1) * c * ρ =
        (L * (α*√B + e) + ↑i * c * ρ) + c * ρ by ring,
        mul_add (exp (ζ * (↑i + 1) * c)) _ (c * ρ)]
      refine add_le_add ?_ (le_mul_of_one_le_left (mul_nonneg hc hρ) h₁)
      rw [show ζ * (↑i + 1) * c = c*ζ + ζ * (↑i * c) by ring,exp_add,
        mul_assoc (exp (c*ζ)) (exp (ζ*(↑i*c)))]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi)) (exp_pos _).le
  intro i hi
  have hi' : (i : ℝ) ≤ N := Nat.cast_le.mpr (hi.trans hj)
  have hm := mul_le_mul_of_nonneg_right hi' hc
  have h₁ : r i ≤ exp (ζ*(N*c)) * (L * (α*√B + e + N*c*ρ)) := by
    refine (le_add_of_nonneg_right (hp i)).trans ((hsum i hi).trans ?_)
    refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hζ)) ?_
      (by positivity) (exp_pos _).le
    rw [mul_add L (α*√B + e)]
    exact add_le_add_right ((mul_le_mul_of_nonneg_right hm hρ).trans
      (le_mul_of_one_le_left (by positivity) hL')) _
  refine (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans_eq ?_
  rw [show 2*A*η + ζ*(N*c) = A*η + ζ*(N*c) + A*η by ring,exp_add,exp_add]
  unfold L
  ring

/-- Convert the additive mass and terminal errors to the squared estimate.
The coefficient of their squared norms is fixed by α and β alone. -/
theorem band_moment_z (ha : 0 < α) (hb : α < β) (hc : 0 ≤ c) (hu : c < 1)
    (hζ : 0 ≤ ζ) (hA : 0 ≤ A) (hη : 0 < η) (he : 0 ≤ e) (hρ : 0 ≤ ρ)
    (hj : j ≤ N) (hr : ∀ i ≤ j, 0 ≤ r i) (h₀ : r 0 ≤ exp (A*η) * e)
    (hstep : ∀ i < j, r (i+1) ≤ (1+c*ζ)*r i +
      c*bandExponent α c i * (exp (A*η) * √B) + c*ρ)
    (hB : 0 ≤ B) (hm : 0 ≤ m) (hξ : 0 < ξ) {τ C₀ : ℝ}
    (herr : e^2 + (N*c*ρ)^2 ≤ τ*m + C₀) :
    let b := (α+β)/2
    let Q := b/α
    let Γ := 2*β^2*Q^2 / (β^2 - b^2)
    2*A*η + ζ*(N*c) ≤ log Q → Γ*τ ≤ ξ*η^2 → Γ*C₀ ≤ C →
    ∀ i ≤ j, ∀ z : ℝ, z ≤ (exp (A*η) * r i)^2 →
      z ≤ β^2*B + ξ * (B + η^2*m) + C := by
  intro b Q Γ hq hτ hC i hi z hz
  have hb' : 0 < b := by unfold b; linarith only [ha,hb]
  have hg : 0 < β^2 - b^2 := by
    have hl : b < β := by unfold b; linarith only [hb]
    nlinarith only [hl,hb']
  have hQ : 0 < Q := div_pos hb' ha
  have hΓ : 0 ≤ Γ := div_nonneg (by positivity) hg.le
  let v := e + N*c*ρ
  have hq' := exp_le_exp.mpr hq
  rw [exp_log hQ] at hq'
  have h := band_moment_z_iterate ha hc hu hζ hA hη he hρ hj hr h₀ hstep i hi
  have ha' : Q * α = b := div_mul_cancel₀ _ ha.ne'
  have hz' : z ≤ (b*√B + Q*v)^2 := by
    apply hz.trans
    refine pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (hr i hi)) ?_ _
    exact (h.trans (mul_le_mul_of_nonneg_right hq' (by positivity))).trans_eq
      (by rw [← ha'];unfold v;ring)
  have hv : v^2 ≤ 2*(e^2 + (N*c*ρ)^2) := by
    unfold v
    linarith only [sq_nonneg (e - N*c*ρ)]
  have hw : β^2*Q^2*v^2 ≤ (β^2 - b^2) * (ξ*η^2*m + C) := by
    have h₁ : Γ * (e^2 + (N*c*ρ)^2) ≤ ξ*η^2*m + C := by
      linarith only [mul_le_mul_of_nonneg_left herr hΓ,mul_le_mul_of_nonneg_right hτ hm,hC]
    unfold Γ at h₁
    rw [div_mul_eq_mul_div,div_le_iff₀ hg] at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ β^2*Q^2)]
  have hs : (β^2 - b^2) * (b*√B + Q*v)^2 ≤
      (β^2 - b^2) * β^2 * B + β^2*Q^2*v^2 := by
    have h₁ := congrArg (fun x => (β^2 - b^2) * β^2 * x) (sq_sqrt hB)
    linarith only [h₁,sq_nonneg ((β^2 - b^2)*√B - b*Q*v)]
  apply (mul_le_mul_iff_right₀ hg).mp
  linarith only [mul_le_mul_of_nonneg_left hz' hg.le,hs,hw,
    mul_nonneg hg.le (mul_nonneg hξ.le hB)]

end RemovableSingularityLean.Weights
