/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCircle
public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing reference circles at the same angle

§5. Absorb the two different radii in the
respective frame vectors. The normalized angular parameters
agree exactly, even for starting points on different levels.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open OneSidedCurvature
open scoped Real RealInnerProductSpace ContDiff


open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

private theorem flux_circle_scaled {r : ℝ} (hr : 0 < r) (θ : ℝ) (x e v : E3) :
    fluxCircle r (θ*r) x e v =
      x + ((Real.cos θ-1) • r • e + Real.sin θ • r • v) := by
  simp only [fluxCircle,mul_div_cancel_right₀ _ hr.ne',smul_add,smul_comm r (Real.cos θ-1),
    smul_comm r (Real.sin θ)]

private theorem flux_frame_scaled {r s : ℝ} (hr : 0 < r) (e f : E3) (hf : ‖f‖ ≤ 1) :
    ‖r • e - s • f‖ ≤ r * ‖e-f‖ + |r-s| := by
  have hh := norm_sub_le_norm_sub_add_norm_sub (r • e) (r • f) (s • f)
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    Real.norm_eq_abs] at hh
  exact hh.trans (add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hf) _)

private theorem flux_cross_norm_le (n e : E3) : ‖tubeCross n e‖ ≤ ‖n‖ * ‖e‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [tubeCross_norm_sq,mul_pow]
  exact sub_le_self _ (sq_nonneg _)

private theorem flux_cross_diff {n m e f : E3} (hn : ‖n‖ = 1) (hf : ‖f‖ = 1) :
    ‖tubeCross n e - tubeCross m f‖ ≤ ‖e-f‖ + ‖n-m‖ := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (tubeCross n e) (tubeCross n f) (tubeCross m f)
  have he : tubeCross n e - tubeCross n f = tubeCross n (e-f) := (map_sub (tubeCrossL n) e f).symm
  have hm : tubeCross n f - tubeCross m f = tubeCross (n-m) f := by
    change tubeCrossL n f - tubeCrossL m f = tubeCrossL (n-m) f
    rw [map_sub]
    rfl
  rw [he,hm] at ht
  simpa only [hn,hf,one_mul,mul_one] using ht.trans
    (add_le_add (flux_cross_norm_le _ _) (flux_cross_norm_le _ _))

theorem flux_circle_pair {x y e f n m : E3} {r s δ : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hxy : dist x y ≤ δ*r) (hrs : |r-s| ≤ δ*r)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hf : ‖f‖ = 1)
    (he : ‖e-f‖ ≤ δ) (hν : ‖n-m‖ ≤ 4*δ) (θ : ℝ) :
    dist (fluxCircle r (θ*r) x e (tubeCross n e))
      (fluxCircle s (θ*s) y f (tubeCross m f)) ≤ 19*δ*r := by
  have h₀ : ‖tubeCross m f‖ ≤ 1 := by simpa [hm,hf] using flux_cross_norm_le m f
  have h₁ := (flux_frame_scaled hr e f hf.le).trans
    (add_le_add (mul_le_mul_of_nonneg_left he hr.le) hrs)
  have h₂ := (flux_frame_scaled hr (tubeCross n e) (tubeCross m f) h₀).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      ((flux_cross_diff hn hf).trans (add_le_add he hν)) hr.le) hrs)
  have hδ := (norm_nonneg _).trans he
  have h₃ : max ‖r • e - s • f‖ ‖r • tubeCross n e - s • tubeCross m f‖ ≤ 6*δ*r :=
    max_le (by linarith only [h₁,mul_nonneg hδ hr.le]) (by linarith only [h₂])
  have h₄ := (flux_circle_norm one_pos θ _ _).trans
    (mul_le_mul_of_nonneg_left h₃ (by norm_num))
  simp only [one_smul,div_one,mul_one] at h₄
  rw [flux_circle_scaled hr,flux_circle_scaled hs,dist_eq_norm,add_sub_add_comm,
    add_sub_add_comm ((Real.cos θ-1) • r • e),← smul_sub,← smul_sub]
  rw [dist_eq_norm] at hxy
  exact (norm_add_le _ _).trans ((add_le_add hxy h₄).trans_eq (by ring))

end RemovableSingularityLean.IntrinsicFlux
