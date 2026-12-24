/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentSlope
public import RemovableSingularityLean.LocalGeometry.JOBase
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacing the corrected coefficients in the volume integral

§7. The lower bound b(s) ≥ η/2 allows a relative estimate
on the slope. This keeps the energy of X itself in the error. The signed
pairing with Z−X retains its exact coefficient. The auxiliary inequality
for all real multipliers is used for Cauchy–Schwarz after summation.
-/

public section

namespace RemovableSingularityLean.Weights

open Real LocalGeometry
open scoped RealInnerProductSpace ContDiff

theorem band_moment_relative {φ : ℝ → ℝ} {η L s r : ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hd : ∀ x, deriv φ x ≤ 2)
    (hη : 0 < η) (hη' : η ≤ 1) (hs : 0 < s) (hr' : 0 < r)
    (hL : |log r - log s| ≤ L) (t : ℝ) :
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t
    let ρ := ψ r / ψ s
    let ε := 1 - b r / b s
    0 < ρ ∧ ρ ≤ exp L ∧ |ρ - 1| ≤ η*exp L*L ∧ |ε| ≤ η*L ∧ ε*b s = b s - b r := by
  intro ψ b ρ ε
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans hL
  have hp : 0 < ψ s := exp_pos _
  have hb : η/2 ≤ b s := (band_moment_slope hc hmon hl hr hη t s).1
  have hb' := (half_pos hη).trans_le hb
  have he := exp_le_exp.mpr (mul_le_of_le_one_left hL₀ hη')
  refine ⟨div_pos (exp_pos _) hp,?_,?_,?_,?_⟩
  · exact (div_le_iff₀ hp).mpr ((band_psi_log_ratio hc hmon hl hr hη hr' hs hL t).trans
      (mul_le_mul_of_nonneg_right he hp.le))
  · have hh := band_moment_profile_jump hc hmon hl hr hη hs hr' hs hL
      (by rw [sub_self,abs_zero]; exact hL₀) t
    have hu := mul_le_mul (mul_le_mul_of_nonneg_left hL hη.le)
      (mul_le_mul_of_nonneg_right he hp.le) (by positivity) (by positivity)
    rw [show ρ - 1 = (ψ r - ψ s) / ψ s by rw [sub_div,div_self hp.ne'],
      abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (hh.trans hu).trans_eq (by ring)
  · rw [show ε = (b s - b r) / b s by rw [sub_div,div_self hb'.ne'],
      abs_div,abs_of_pos hb',div_le_iff₀ hb',abs_sub_comm]
    have hu := (band_moment_slope_jump hc hmon hd hr' hs η t).trans
      (mul_le_mul_of_nonneg_left hL (by positivity))
    have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ η*L)
    exact hu.trans (by linarith only [hh,mul_nonneg (sq_nonneg η) hL₀])
  · rw [show ε = 1 - b r / b s from rfl,sub_mul,one_mul,div_mul_cancel₀ _ hb'.ne']

private theorem band_moment_weighted_young {A H Z ρ K ξ : ℝ}
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hK : 0 < K) (hξ : 0 < ξ)
    (hρ : 0 < ρ) (hρ' : ρ ≤ K)
    (hZ : ∀ t : ℝ, 2*t*Z ≤ t^2*A + H) :
    ρ*Z ≤ ξ/8*A + (2*K^2/ξ)*H := by
  have ht := hZ (ξ/(4*K))
  have hz : Z ≤ ξ/(8*K)*A + (2*K/ξ)*H := by
    field_simp at ht ⊢
    linarith only [ht]
  refine (mul_le_mul_of_nonneg_left hz hρ.le).trans ?_
  exact (mul_le_mul_of_nonneg_right hρ' (by positivity : 0 ≤ ξ/(8*K)*A + (2*K/ξ)*H)).trans_eq (by
    field_simp)

private theorem band_moment_weighted_point {A X D V Y H Z R U ρ ε L K η ξ : ℝ}
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hK : 0 < K) (hL : 0 ≤ L) (hη : 0 < η) (hξ : 0 < ξ)
    (hρ : 0 < ρ) (hρ' : ρ ≤ K) (hρ'' : |ρ-1| ≤ η*K*L) (hε : |ε| ≤ η*L)
    (hR : 0 ≤ R) (hU : -R ≤ U)
    (hv : ∀ t : ℝ, 2*t*V ≤ t^2*A + D) (hy : ∀ t : ℝ, 2*t*Y ≤ t^2*A + X)
    (hz : ∀ t : ℝ, 2*t*Z ≤ t^2*A + H) :
    A ≤ ρ*(A+U) - ρ*(V+ε*Y+Z) + V + 2*(η*K*L)*(A+X+D) +
      ξ/8*A + K*R + (2*K^2/ξ)*H := by
  have hv' : |V| ≤ (A+D)/2 := abs_le.mpr (by
    constructor <;> linarith only [hv 1,hv (-1)])
  have hy' : |Y| ≤ (A+X)/2 := abs_le.mpr (by
    constructor <;> linarith only [hy 1,hy (-1)])
  have h₀ : (1-ρ)*A ≤ η*K*L*A :=
    mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp hρ'').1]) hA
  have h₁ : (ρ-1)*V ≤ η*K*L*((A+D)/2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hρ'' hv' (abs_nonneg _) (by positivity)
  have h₂ : ρ*(ε*Y) ≤ K*(η*L*((A+X)/2)) := by
    have h : ε*Y ≤ η*L*((A+X)/2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hε hy' (abs_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left h hρ.le).trans (mul_le_mul_of_nonneg_right hρ'
      (by positivity))
  have h₃ := band_moment_weighted_young hA hH hK hξ hρ hρ' hz
  have h₄ := mul_le_mul_of_nonneg_left hU hρ.le
  linarith only [h₀,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right hρ' hR,
    mul_nonneg (by positivity : 0 ≤ η*K*L) (add_nonneg hX hD)]

private theorem band_moment_quadratic {N Y Z : E3} {A : ℝ}
    {P : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hp : ∀ w, ⟪N,w⟫ = 0 → 0 ≤ P w w)
    (hs : ∀ v w, P v w = P w v) (hy : ⟪N,Y⟫ = 0) (hz : ⟪N,Z⟫ = 0)
    (ha : P Y Y ≤ A) (f g t : ℝ) :
    2*t*(f*g*P Y Z) ≤ t^2*(f^2*A) + g^2*P Z Z := by
  have hh := hp ((t*f) • Y - g • Z) (by
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,hy,hz,mul_zero,
      mul_zero,sub_zero])
  simp only [map_sub,map_smul,sub_apply,smul_apply,
    smul_eq_mul,hs Z Y] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ha (sq_nonneg (t*f))]

/-- In the corrected first test H is the cutoff and radial remainder,
so the derivative of the uncorrected weight times ψ(s) is f² Z + f H.
The field in the boundary flux is P Y. Here q includes the coefficient
of the Jacobi potential, u is the nonnegative contribution, and r₁
is the signed first residual. -/
theorem band_moment_bulk_point {φ : ℝ → ℝ} {η L s r ξ : ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hd : ∀ x, deriv φ x ≤ 2)
    (hη : 0 < η) (hη' : η ≤ 1) (hs : 0 < s) (hr' : 0 < r)
    (hL : |log r - log s| ≤ L) (hξ : 0 < ξ) (t : ℝ)
    {F : E3 → E3 → ℝ} {x N Y Z G H : E3} {A q C u r₁ : ℝ} (f : ℝ) :
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t
    let ρ := ψ r / ψ s
    let P := joP F (x,N)
    let X := b s • G
    let D := Z-X
    let V := f^2*P Y D
    let U := ρ*(f^2*A + f^2*(q+u+r₁))
    let W := ρ*(f^2*P Y (Z - b r • G) + f*P Y H)
    ContDiffAt ℝ 3 (Function.uncurry F) (x,N) →
    (∀ w, ⟪N,w⟫ = 0 → 0 ≤ P w w) →
    ⟪N,Y⟫ = 0 → ⟪N,Z⟫ = 0 → ⟪N,G⟫ = 0 → ⟪N,H⟫ = 0 →
    P Y Y ≤ A → 0 ≤ C → -C ≤ q → 0 ≤ u →
      (∀ a : ℝ, 2*a*V ≤ a^2*(f^2*A) + f^2*P D D) ∧
      f^2*A ≤ U - W + V + 2*(η*exp L*L)*(f^2*A + f^2*P X X + f^2*P D D) +
        ξ/8*(f^2*A) + exp L*(f^2*(C+|r₁|)) + (2*(exp L)^2/ξ)*P H H := by
  intro ψ b ρ P X D V U W hF hp hy hz hg hh ha hC hq hu
  let ε := 1 - b r / b s
  obtain ⟨hρ,hρ',hρ'',hε,he⟩ := band_moment_relative hc hmon hl hr hd hη hη' hs hr' hL t
  have hx : ⟪N,X⟫ = 0 := by rw [real_inner_smul_right,hg,mul_zero]
  have hD : ⟪N,D⟫ = 0 := by rw [inner_sub_right,hz,hx,sub_zero]
  have h₀ (w) (hw : ⟪N,w⟫ = 0) := band_moment_quadratic hp (joP_symmetric hF) hy hw ha f
  have h₁ (w) (hw : ⟪N,w⟫ = 0) (a : ℝ) : 2*a*(f^2*P Y w) ≤
      a^2*(f^2*A) + f^2*P w w := by
    simpa only [← sq] using h₀ w hw f a
  have h₂ (a : ℝ) : 2*a*(f*P Y H) ≤ a^2*(f^2*A) + P H H := by
    simpa only [mul_one,one_pow,one_mul] using h₀ H hh 1 a
  have h₃ : -(f^2*(C+|r₁|)) ≤ f^2*(q+u+r₁) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [hq,hu,neg_le_abs r₁]) (sq_nonneg _)
  have he' : Z - b r • G = D + ε • X := by
    unfold X D
    rw [smul_smul,show ε*b s = b s - b r from he,sub_smul,sub_add_sub_cancel]
  have hw : W = ρ*(V + ε*(f^2*P Y X) + f*P Y H) := by
    unfold W V
    rw [he',map_add,map_smul,smul_eq_mul]
    ring
  refine ⟨h₁ D hD,?_⟩
  rw [hw]
  exact band_moment_weighted_point (mul_nonneg (sq_nonneg _) ((hp _ hy).trans ha))
    (mul_nonneg (sq_nonneg _) (hp _ hx)) (mul_nonneg (sq_nonneg _) (hp _ hD))
    (hp _ hh) (exp_pos L) ((abs_nonneg _).trans hL) hη hξ hρ hρ' hρ'' hε
    (by positivity) h₃ (h₁ D hD) (h₁ X hx) h₂

end RemovableSingularityLean.Weights
