/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lower estimate away from a small disk

§2. If a positive solution stays above a level on a small
disk, a power of its radius times that level is a lower bound
throughout the concentric half disk.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff


local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

private theorem dt_radial_gain {d R c : ℝ} {n : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hdr : d ≤ R/2) (hr : R ≤ 1) (hc : 0 < c) : c ≤ c / d^n - c / R^n := by
  have hR : 0 < R := by linarith
  have hd' : d^n * 2 ≤ R^n := by
    have h2 : (2 : ℝ) ≤ 2^n := by
      simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 1 ≤ n from hn)
    exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ d^n)).trans
      (by rw [← mul_pow]; gcongr; linarith)
  have hu : c ≤ c / R^n := (le_div_iff₀ (by positivity : 0 < R^n)).mpr
    (mul_le_of_le_one_right hc.le (pow_le_one₀ hR.le hr))
  have hl : 2*(c / R^n) ≤ c / d^n := by
    field_simp
    linarith only [hd']
  linarith only [hu,hl]

theorem dt_spread {ν K r R B : ℝ} {m : ℕ} {p : E} {A : E → Mat} {v : E → ℝ} {U : Set E}
    (hν : 0 < ν) (hK : 0 < K) (hm : 1 ≤ m)
    (hex : 2*K < (m+1 : ℝ)*ν) (hr : 0 < r) (hr' : r ≤ 1) (hR : R ≤ 1) (hB : 0 < B)
    (h : dtPositive ν K A v U) (hu : closedBall p R ⊆ U)
    (hinner : ∀ z ∈ closedBall p r, B ≤ v z)
    (y : E) (hy : dist y p ≤ R/2) : B * r^(2*m) ≤ v y := by
  have hn : 0 < m := hm
  rcases le_total (dist y p) r with hl|hl
  · exact (mul_le_of_le_one_right hB.le (pow_le_one₀ hr.le hr')).trans (hinner y hl)
  have hc : 0 < B * r^(2*m) := by positivity
  have hd := hr.trans_le hl
  refine (dt_radial_gain (by omega : 0 < 2*m) hd hy hR hc).trans
    (dt_annulus hν hK (by exact_mod_cast hm) hex hr hR hc h hu ?_ y ⟨hl,by linarith⟩)
  rwa [mul_div_cancel_right₀ _ (by positivity : r^(2*m) ≠ 0)]

end RemovableSingularityLean.LocalGeometry
