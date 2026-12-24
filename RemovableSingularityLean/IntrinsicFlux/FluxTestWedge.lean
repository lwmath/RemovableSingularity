/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxParameterWedge
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The contribution from differentiating the squared test

§5. Each product of a test derivative and a normal
derivative has exactly one angular column. Its length contributes
one factor of the unsigned polar Jacobian.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "D" => fderiv ℝ

/-- The extra coefficient of the weighted exterior derivative. -/
@[expose] noncomputable def fluxTestWedge (u : Q → ℝ) (H : Q → Cov) (N : Q → E3) (q : Q) : ℝ :=
  fluxParameterWedge (fun z => u z ^ 2 • H z) N q - u q ^ 2 * fluxParameterWedge H N q

theorem flux_test_wedge {u : Q → ℝ} {H : Q → Cov} {N : Q → E3} {q : Q}
    (hu : DifferentiableAt ℝ u q) (hH : DifferentiableAt ℝ H q) :
    fluxTestWedge u H N q = 2*u q *
      (D u q (1,0) * H q (D N q (0,1)) - D u q (0,1) * H q (D N q (1,0))) := by
  have hd : D (fun z => u z ^ 2 • H z) q =
      u q ^ 2 • D H q + (D (u ^ 2) q).smulRight (H q) :=
    fderiv_smul (hu.pow 2) hH
  unfold fluxTestWedge fluxParameterWedge
  rw [hd, fderiv_pow 2 hu]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, Nat.reduceSub, pow_one, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

theorem flux_test_wedge_bound {u : Q → ℝ} {H : Q → Cov} {N X : Q → E3} {q : Q}
    {M g k : ℝ} (hu : DifferentiableAt ℝ u q) (hH : DifferentiableAt ℝ H q)
    (hc : ‖H q‖ ≤ M) (hg : 0 ≤ g) (hx : ‖D X q (1,0)‖ = 1)
    (hb : ∀ w : Q, |D u q w| ≤ g * ‖D X q w‖ ∧ ‖D N q w‖ ≤ k * ‖D X q w‖) :
    |fluxTestWedge u H N q| ≤
      2*M * (g^2 + (1+k^2) * u q ^ 2) * ‖D X q (0,1)‖ := by
  have hM := (norm_nonneg _).trans hc
  have h (v w : Q) : |D u q v * H q (D N q w)| ≤
      g * ‖D X q v‖ * (M * (k * ‖D X q w‖)) := by
    rw [abs_mul]
    refine mul_le_mul (hb v).1 ?_ (abs_nonneg _) (by positivity)
    rw [← Real.norm_eq_abs]
    exact ((H q).le_of_opNorm_le hc _).trans (mul_le_mul_of_nonneg_left (hb w).2 hM)
  rw [flux_test_wedge hu hH,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (h (1,0) (0,1)) (h (0,1) (1,0)))) (by positivity)).trans ?_
  rw [hx]
  have hy : 2 * |u q| * g * k ≤ g^2 + (1+k^2) * u q ^ 2 := by
    have hh := sq_nonneg (g - |u q| * k)
    rw [sub_sq, mul_pow, sq_abs] at hh
    linarith only [hh,sq_nonneg (u q)]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy
    (show 0 ≤ 2*M by positivity)) (norm_nonneg (D X q (0,1)))]


end RemovableSingularityLean.IntrinsicFlux
