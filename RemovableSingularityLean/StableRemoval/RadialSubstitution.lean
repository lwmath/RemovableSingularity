/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialPhysical
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise error in the radial test

§7. Decompose fΓ into 2Df and the cutoff
error. The square of fΓ is then controlled by the original energy and
the squared cutoff error, without a new norm hypothesis on Γ.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}

/-- Squared defect of the approximate logarithmic derivative. -/
@[expose] noncomputable def radialDefect (S : Set E3) (f : E3 → ℝ) (Γ : E3 → E3)
    (x : E3) : ℝ :=
  ‖f x • Γ x - (2:ℝ) • (‖x‖ • gapBaseGradient S f x)‖^2

/-- The integrand obtained by testing with the radial vector aR. -/
@[expose] noncomputable def radialTest (S : Set E3) (N : E3 → E3) (a f : E3 → ℝ)
    (x : E3) : ℝ :=
  f x * a x * ⟪(2:ℝ) • (‖x‖ • gapBaseGradient S f x), ‖x‖⁻¹ • svProj (N x) x⟫

private theorem radial_substitution_scalar {D θ f r g v h δ G j : ℝ} (hD : 0 ≤ D)
    (ht : 0 < θ) (ht' : θ ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ θ) (hh : |h| ≤ 1)
    (hG : G^2 ≤ 2*δ^2 + 8*g^2)
    (hj : |j| ≤ D * (|f| * G * (h^2 + v + r) + |f| * δ)) :
    θ * Real.sqrt θ * |j| ≤ D * (7*δ^2 + 25*θ*(g^2 + f^2*v^2) +
      θ^2*(f^2*h^2) + 2*θ^3*f^2) := by
  let q := Real.sqrt θ
  have hq : q^2 = θ := Real.sq_sqrt ht.le
  have hy (z : ℝ) : q * (|f| * G * z) ≤ G^2 + θ*f^2*z^2 := by
    have hu := sq_nonneg (q*|f| * z - G)
    rw [sub_sq,mul_pow,mul_pow,hq,sq_abs] at hu
    linarith only [hu,sq_nonneg G,show 0 ≤ θ*f^2*z^2 by positivity]
  have hc : θ*q*(|f| * δ) ≤ θ^3*f^2 + δ^2 := by
    have hu := sq_nonneg (θ*q*|f| - δ)
    rw [sub_sq,mul_pow,mul_pow,hq,sq_abs] at hu
    linarith only [hu,sq_nonneg δ,show 0 ≤ θ^3*f^2 by positivity]
  have hr₂ : r^2 ≤ θ := by
    rw [sq]
    exact (mul_le_of_le_one_left hr (hr'.trans ht')).trans hr'
  have hh₂ : (h^2)^2 ≤ h^2 := by
    rw [sq (h^2)]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      rw [← sq_abs h]
      exact pow_le_one₀ (abs_nonneg _) hh)
  have he : q*(|f| * G * (h^2+v+r)) ≤
      6*δ^2 + 24*g^2 + f^2*v^2 + θ*(f^2*h^2) + θ^2*f^2 := by
    linarith only [hy (h^2),hy v,hy r,hG,
      mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ θ*f^2 by positivity),
      mul_le_mul_of_nonneg_left hh₂ (show 0 ≤ θ*f^2 by positivity),
      mul_le_mul_of_nonneg_right ht' (show 0 ≤ f^2*v^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ θ*Real.sqrt θ)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hD
  change θ*q * _ ≤ _
  linarith only [hc,mul_le_mul_of_nonneg_left he ht.le,
    mul_le_mul_of_nonneg_right ht' (sq_nonneg δ),show 0 ≤ θ*g^2 by positivity,
    show 0 ≤ θ*f^2*v^2 by positivity]

theorem radial_substitution_point {F : E3 → E3 → ℝ} {S : Set E3} {N e Γ : E3 → E3}
    {f : E3 → ℝ} {θ D : ℝ} {x : E3} (ht : 0 < θ) (ht' : θ ≤ 1)
    (hD : 0 ≤ D) (hx : x ≠ 0) (hn : ‖N x‖ = 1) (hr : f x ≠ 0 → ‖x‖ ≤ θ)
    (ha : |radialA F N e x| ≤ D)
    (hX : f x ≠ 0 →
      |joP F (x,N x) (Γ x) (radialX F S N e x) -
        radialA F N e x * ⟪Γ x, ‖x‖⁻¹ • svProj (N x) x⟫| ≤
        D * ‖Γ x‖ * ((⟪x,N x⟫/‖x‖)^2 + ‖x‖*gapBaseCurvature S x + ‖x‖)) :
    θ * Real.sqrt θ * |f x^2 * joP F (x,N x) (Γ x) (radialX F S N e x) -
      radialTest S N (radialA F N e) f x| ≤ D *
        (7 * radialDefect S f Γ x +
          25*θ*(‖x‖^2 * ‖gapBaseGradient S f x‖^2 + f x^2*‖x‖^2*gapBaseCurvature S x^2) +
          θ^2*(f x^2*(⟪x,N x⟫/‖x‖)^2) + 2*θ^3*f x^2) := by
  by_cases hz : f x = 0
  · simp [radialTest,hz]
    unfold radialDefect
    positivity
  let R := ‖x‖⁻¹ • svProj (N x) x
  let Y := (2:ℝ) • (‖x‖ • gapBaseGradient S f x)
  let Z := f x • Γ x - Y
  let a := radialA F N e x
  let P := joP F (x,N x) (Γ x) (radialX F S N e x)
  let h := ⟪x,N x⟫/‖x‖
  let g := ‖x‖ * ‖gapBaseGradient S f x‖
  let v := ‖x‖ * gapBaseCurvature S x
  have hR : ‖R‖ ≤ 1 := by
    rw [show R = ‖x‖⁻¹ • svProj (N x) x from rfl,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (tube_proj_le hn x)
      (inv_nonneg.mpr (norm_nonneg _))).trans_eq (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx))
  have hh : |h| ≤ 1 := by
    unfold h
    rw [abs_div,abs_of_nonneg (norm_nonneg _),div_le_iff₀ (norm_pos_iff.mpr hx),one_mul]
    simpa only [hn,mul_one] using abs_real_inner_le_norm x (N x)
  have hG : ‖f x • Γ x‖^2 ≤ 2*‖Z‖^2 + 8*g^2 := by
    have he : ‖Y‖ = 2*g := by
      unfold Y g
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hu := norm_add_le Z Y
    rw [show Z + Y = f x • Γ x from sub_add_cancel _ _,he] at hu
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2,sq_nonneg (‖Z‖-2*g)]
  have heq : f x^2 * P - radialTest S N (radialA F N e) f x =
      f x^2 * (P-a*⟪Γ x,R⟫) + f x*a*⟪Z,R⟫ := by
    change f x^2 * P - f x*a*⟪Y,R⟫ = _
    simp only [Z,inner_sub_left,real_inner_smul_left]
    ring
  have hu : |f x^2 * P - radialTest S N (radialA F N e) f x| ≤
      D * (|f x| * ‖f x • Γ x‖ * (h^2+v+‖x‖) + |f x| * ‖Z‖) := by
    rw [heq,mul_add D]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (sq_nonneg _),norm_smul,Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hX hz) (sq_nonneg (f x))).trans_eq ?_
      change f x^2 * (D * ‖Γ x‖ * (h^2+v+‖x‖)) = _
      rw [← mul_assoc |f x|,← sq,sq_abs]
      ring
    rw [abs_mul,abs_mul]
    have hZ := (abs_real_inner_le_norm Z R).trans (mul_le_of_le_one_right (norm_nonneg _) hR)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hZ
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h := radial_substitution_scalar hD ht ht' (norm_nonneg x) (hr hz) hh hG hu
  simpa only [v,g,mul_pow,← mul_assoc] using! h

end RemovableSingularityLean.StableRemoval
