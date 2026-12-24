/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBandCore
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A first lower bound for the radius on the second sheet

§6. Only use the initial pair of patches.
Every competitor in the definition of the radius pays either the
distance to leave the half disk or the reciprocal curvature cost there.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry RemovalCriteria
open scoped ENNReal RealInnerProductSpace InnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_band_lower {T : Set E3} {c e y : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} {ρ d C : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hd : d ∈ Ioc (0 : ℝ) 1)
    (hC : 0 < C) (hcap : ρ ≤ ‖c‖ / 100) (hnear : ‖y - c‖ ≤ ρ)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hv : tubeWallUnit T c e (ρ * d) i v) :
    let g := fun z => c + (ρ * d) • (i z + v z • e)
    g 0 = y →
    (∀ z ∈ ball 0 (1 / 2), gapBaseCurvature T (g z) ≤ C / ρ) →
    ρ * min (d / 2) (1 / (1 + C)) ≤ cappedRadius T (‖y‖ / 100) y := by
  intro g hcenter hcurv
  have hrad := mul_le_mul_of_nonneg_left (min_le_left (d / 2) (1 / (1 + C))) hρ.1.le
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ cappedRadius T (‖y‖ / 100) y from
    ENNReal.toReal_nonneg), ofReal_cappedRadius]
  refine le_min (ENNReal.ofReal_le_ofReal (hrad.trans ?_)) (le_iInf₂ fun x _ => ?_)
  · have hh := (norm_sub_norm_le c y).trans ((norm_sub_rev c y).le.trans hnear)
    linarith only [hh,hcap,hρ.1,mul_le_mul_of_nonneg_left hd.2 hρ.1.le]
  rcases lt_or_ge (intrinsicEDist T y x) (ENNReal.ofReal (ρ * d * (1 / 2))) with hx | hx
  · rw [← hcenter] at hx
    obtain ⟨z,hz,rfl⟩ := tube_band_core (mul_pos hρ.1 hd.1)
      (by norm_num : (0:ℝ) < 1 / 2) (by norm_num) he hi hv x hx
    have hk := (le_div_iff₀' hρ.1).mp (hcurv z hz)
    have hpos := add_pos_of_pos_of_nonneg zero_lt_one (gapBaseCurvature_nonneg T (g z))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_add_of_nonneg_left bot_le)
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hρ.1.le).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) hpos]
    linarith only [hk,hρ.2]
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (hx.trans (le_add_of_nonneg_right bot_le))
    rw [mul_assoc,mul_one_div]
    exact hrad

end RemovableSingularityLean.OneSidedCurvature
