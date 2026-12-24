/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCovectorDirection
public import RemovableSingularityLean.StableRemoval.RadialWedgeLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation of the angular derivative in Stokes' formula

§7. In the adapted frame the transverse derivative
produces the angular pairing with A e. Its sign is opposite to the
sign of the second summand of the exterior derivative.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "D" => fderiv ℝ

private theorem radial_product_rate {r f d M g k z : ℝ} {a b c : Cov}
    (hr : 0 ≤ r) (hd : |d| ≤ g)
    (ha : ‖a‖ ≤ M) (hb : ‖r • b - z • c‖ ≤ 4*M*k) :
    ‖r • (f^2 • b + (2*f*d) • a) - (f^2*z) • c‖ ≤
      f^2 * (4*M*k) + (2*|f| * (r*g))*M := by
  have he : r • (f^2 • b + (2*f*d) • a) - (f^2*z) • c =
      f^2 • (r • b - z • c) + (r*(2*f*d)) • a := by module
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg hr,
    abs_of_pos (by norm_num : (0:ℝ) < 2),mul_left_comm r (2*|f|)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hr)
    (by positivity)) ha (norm_nonneg _) (by have := (abs_nonneg _).trans hd; positivity)

theorem radial_stokes_point {S : Set E3} {N e : E3 → E3} {B : Data → Cov} {M : ℝ}
    (hB : ContDiff ℝ ∞ (radialAtOrigin B)) (hM : 0 < M)
    (hb : ∀ p : Data, ((0,p.1.2),p.2) ∈ fluxFrames →
      ‖radialAtOrigin B p‖ ≤ M ∧ ‖D (radialAtOrigin B) p‖ ≤ M)
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hγ : ∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y)
    (f : E3 → ℝ) {x : E3} (hx : x ∈ S) (hx' : x ≠ 0) :
    |radialAngular S N e f (fluxAngularD B) x +
      radialWedgeJet S N e (radialCovector N e B) (x,f x,gapBaseGradient S f x)| ≤
        8*M * radialCost S N f x := by
  let E := fluxOrientedFrame (N x) (e x)
  let v := tubeCross (N x) (e x)
  let H := radialCovector N e B
  let A := svShape S N x
  let C := fluxAngularD B ((0,N x),E)
  let g := gapBaseGradient S f x
  let L : E3 →L[ℝ] Cov := f x^2 • fderivWithin ℝ H S x +
    ((2*f x) • innerSL ℝ g).smulRight (H x)
  let r := ‖x‖
  let κ := gapBaseCurvature S x
  let m := |⟪x,N x⟫/r| + r*κ + r
  let D₀ := f x^2 * (4*M*m) + (2*|f x| * (r*‖g‖))*M
  have hr : 0 ≤ r := norm_nonneg _
  have hk : 0 ≤ κ := gapBaseCurvature_nonneg S x
  have hD₀ : 0 ≤ D₀ := by unfold D₀ m; positivity
  obtain ⟨ho,hu⟩ := flux_oriented_frame (hn x hx).1 (he x hx).1 (he x hx).2
  have hv : ‖v‖ = 1 := ho.1 1
  have htv : ⟪N x,v⟫ = 0 := hu 1
  have hH : ‖H x‖ ≤ M := by
    have h₀ : 0 ≤ radialSpeed N x := Real.sqrt_nonneg _
    have h₁ : radialSpeed N x ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
    have ha := (hb ((0,N x),E) (flux_frames_mem (by simp) (hn x hx).1 ho hu)).1
    unfold H radialCovector
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h₀ h₁)).trans ha
  have hL (w) (hw : ‖w‖ = 1) (ht : ⟪N x,w⟫ = 0) :
      ‖r • L w - (f x^2 * (radialSpeed N x * ⟪w,v⟫)) • C‖ ≤ D₀ := by
    have hd : |⟪g,w⟫| ≤ ‖g‖ := by
      simpa only [hw,mul_one] using abs_real_inner_le_norm g w
    have hb' := radial_covector_direction hB hM hb hs hc hn he hγ hx hx' hw ht
    simp only [L,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
      smul_eq_mul]
    exact radial_product_rate hr hd hH hb'
  have h₀ := hL _ (he x hx).1 (he x hx).2
  have h₁ := hL v hv htv
  have ht : ⟪e x,v⟫ = 0 := ho.2 (by decide : (0:Fin 2) ≠ 1)
  rw [ht,mul_zero,mul_zero,zero_smul,sub_zero] at h₀
  rw [real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at h₁
  let L₁ := r • L v - (f x^2 * radialSpeed N x) • C
  have h₀' : |(r • L (e x)) (A v)| ≤ D₀ * κ := by
    rw [← Real.norm_eq_abs]
    exact ((r • L (e x)).le_of_opNorm_le h₀ _).trans (mul_le_mul_of_nonneg_left
      (full_turn_normal_bound hs hx hc hn hv htv) hD₀)
  have h₁' : |L₁ (A (e x))| ≤ D₀ * κ := by
    rw [← Real.norm_eq_abs]
    exact (L₁.le_of_opNorm_le h₁ _).trans (mul_le_mul_of_nonneg_left
      (full_turn_normal_bound hs hx hc hn (he x hx).1 (he x hx).2) hD₀)
  have hid : radialAngular S N e f (fluxAngularD B) x +
      radialWedgeJet S N e H (x,f x,g) =
      r * ((r • L (e x)) (A v) - L₁ (A (e x))) := by
    change radialSpeed N x * (f x^2 * C (r • A (e x))) +
      r^2 * (L (e x) (A v) - L v (A (e x))) = _
    simp only [L₁,map_smul,sub_apply,smul_apply,smul_eq_mul]
    ring
  rw [hid,abs_mul,abs_of_nonneg hr]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₀' h₁')) hr).trans ?_
  change r * (D₀ * κ + D₀ * κ) ≤ 8*M * (f x^2*r*(1+r*κ) + f x^2*(r*κ)^2 +
    |f x| * (r*‖g‖)*(r*κ) + f x^2*|⟪x,N x⟫/r| * (r*κ))
  unfold D₀ m
  linarith only [show 0 ≤ M*f x^2*r by positivity,show 0 ≤ M*|f x| * r^2*‖g‖*κ by positivity]

end RemovableSingularityLean.StableRemoval
