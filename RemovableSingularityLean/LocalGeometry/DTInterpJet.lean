/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTInterpStep
import RemovableSingularityLean.LocalGeometry.DTJetDifference
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation of the first two graph derivatives

§2. Interpolate the small gradient difference with a
uniform half-Hölder seminorm for the Hessians. Larger separations
are covered by the individual jet bounds.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

theorem dt_interp_jet {r R B H : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (hB : 0 < B) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u v : Plane → ℝ) (b : ℝ), 0 < b →
      (∀ y ∈ ball 0 R, ContDiffAt ℝ 2 u y) →
      (∀ y ∈ ball 0 R, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball 0 R, ‖(D u y, D (D u) y)‖ ≤ H) →
      (∀ y ∈ ball 0 R, ‖(D v y, D (D v) y)‖ ≤ H) →
      (∀ y ∈ ball 0 R, ∀ z ∈ ball 0 R,
        ‖D (D u) y - D (D u) z‖ ≤ H * dist y z ^ ((1 : ℝ) / 2)) →
      (∀ y ∈ ball 0 R, ∀ z ∈ ball 0 R,
        ‖D (D v) y - D (D v) z‖ ≤ H * dist y z ^ ((1 : ℝ) / 2)) →
      (∀ y ∈ ball 0 R, ‖D (v - u) y‖ ≤ B * b) →
      ∀ x ∈ ball 0 r,
        ‖(D v x, D (D v) x) - (D u x, D (D u) x)‖ ≤ C * b ^ ((3 : ℝ)⁻¹) := by
  have hd := sub_pos.mpr hrR
  let C := max (2 * B + 2 * H) (2 * H / (R - r))
  have hC : 2 * B + 2 * H ≤ C := le_max_left _ _
  refine ⟨C, (by positivity : 0 < 2 * B + 2 * H).trans_le hC, ?_⟩
  intro u v b hb hu hv hju hjv hhu hhv hg x hx
  let t := b ^ ((3 : ℝ)⁻¹)
  have ht : 0 < t := by unfold t; positivity
  have ht₃ : t ^ 3 = b := by
    simpa only [t, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hb.le (by decide : 3 ≠ 0)
  have hx' : x ∈ ball 0 R := ball_subset_ball hrR.le hx
  rcases le_or_gt t (R - r) with hsmall | hbig
  · have ht₁ : t ≤ 1 := by linarith
    have ht₂ : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_left ht.le ht₁
    have he (y) (hy : y ∈ ball 0 R) := (dt_jet_sub (hu y hy) (hv y hy)).2
    have hdif (y) (hy : y ∈ ball 0 R) : DifferentiableAt ℝ (D (v - u)) y :=
      (((hv y hy).sub (hu y hy)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hh (y) (hy : y ∈ ball 0 R) (z) (hz : z ∈ ball 0 R) :
        ‖D (D (v - u)) y - D (D (v - u)) z‖ ≤ 2 * H * dist y z ^ ((1 : ℝ) / 2) := by
      rw [he y hy, he z hz, sub_sub_sub_comm]
      refine (norm_sub_le (D (D v) y - D (D v) z) (D (D u) y - D (D u) z)).trans ?_
      linarith only [hhu y hy z hz, hhv y hy z hz]
    have hess := dt_interp_step hB.le (by positivity : 0 ≤ 2 * H) ht
      (ht₂.trans hsmall) hdif (by rw [ht₃]; exact hg) hh hx
    rw [Prod.norm_def]
    change max ‖D v x - D u x‖ ‖D (D v) x - D (D u) x‖ ≤ C * t
    rw [← he x hx', ← fderiv_sub ((hv x hx').differentiableAt (by decide))
      ((hu x hx').differentiableAt (by decide))]
    refine max_le ((hg x hx').trans (mul_le_mul (by linarith only [hC,hB,hH]) ?_ hb.le
      (by linarith only [hC,hB,hH]))) (hess.trans (mul_le_mul_of_nonneg_right hC ht.le))
    rw [← ht₃, pow_succ]
    exact mul_le_of_le_one_left ht.le (ht₂.trans ht₁)
  · refine (norm_sub_le (D v x, D (D v) x) (D u x, D (D u) x)).trans
      ((add_le_add (hjv x hx') (hju x hx')).trans ?_)
    rw [← two_mul]
    have h := (div_le_iff₀ hd).mp (show 2 * H / (R-r) ≤ C from le_max_right _ _)
    exact h.trans (mul_le_mul_of_nonneg_left hbig.le (by linarith only [hC,hB,hH]))

end RemovableSingularityLean.LocalGeometry
