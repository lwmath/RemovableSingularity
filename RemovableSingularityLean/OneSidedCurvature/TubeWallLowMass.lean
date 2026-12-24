/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBallArea
import RemovableSingularityLean.OneSidedCurvature.TubeBallPacking
import Mathlib.Tactic.Linarith

/-!
# Area near a low point and the cost of a small curvature radius

§4. Use an intrinsic ball at half the smaller
of the height threshold and the capped radius. If the radius sets
the scale, the same ball gives a lower bound for its negative moment.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry
open scoped ENNReal

local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

theorem tube_wall_low_mass :
    ∃ c : ℝ, 0 < c ∧ ∀ {S K : Set E3} {x : E3} {d τ η : ℝ} {h : E3 → ℝ},
      embedded_surface S → x ∈ S → IsCompact K → K ⊆ S → d ∈ Ioc (0 : ℝ) 1 →
      0 < τ → 0 < η →
      (∀ y ∈ S, dist y x ≤ d → y ∈ K ∧ h y ≤ h x + 2 * dist y x) → h x ≤ τ →
      ∃ t ∈ Ioc (0 : ℝ) 1, E (c * t ^ 2) ≤ μ {y ∈ S | h y ≤ 2 * τ} ∧
        (τ = 2 * t ∨ E (c * t ^ 2 * (4 * t) ^ (-(2 + η))) ≤
          ∫⁻ y in K, E (cappedRadius S d y ^ (-(2 + η))) ∂μ) := by
  obtain ⟨c, hc, harea⟩ := tube_ball_area
  refine ⟨c, hc, ?_⟩
  intro S K x d τ η h hs hx hk hks hd hτ hη hloc hh
  let t := min (τ / 2) (cappedRadius S d x / 2)
  have hr := cappedRadius_pos hs hd.1 hx
  have ht : 0 < t := lt_min (half_pos hτ) (half_pos hr)
  have htτ : t ≤ τ / 2 := min_le_left _ _
  have htr : t ≤ cappedRadius S d x / 2 := min_le_right _ _
  have htd := htr.trans ((half_le_self hr.le).trans (cappedRadius_le_cap hd.1.le S x))
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, htd.trans hd.2⟩
  let V := {y ∈ S | intrinsicEDist S x y < E t}
  have hsub (y) (hy : y ∈ V) : y ∈ K ∧ h y ≤ 2 * τ := by
    have hu := (edist_le_intrinsicEDist S x y).trans hy.2.le
    rw [edist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff ht.le] at hu
    obtain ⟨hyk, hhy⟩ := hloc y hy.1 (hu.trans htd)
    exact ⟨hyk, by linarith only [hhy, hu, htτ, hh]⟩
  have hvol : E (c * t ^ 2) ≤ μ V := by
    refine harea hs hx hk hks ht' ?_
    intro y hy hy'
    have hcurv := gapBaseCurvature_le_of_intrinsicEDist_le_half hs hd.1 hx hy
      (hy'.le.trans (ENNReal.ofReal_le_ofReal htr))
    refine ⟨(hsub y ⟨hy, hy'⟩).1, (mul_le_mul_of_nonneg_left hcurv ht.le).trans ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ hr, one_mul]
    linarith only [htr]
  refine ⟨t, ht', hvol.trans (measure_mono fun y hy => ⟨hy.1, (hsub y hy).2⟩), ?_⟩
  rcases le_total (τ / 2) (cappedRadius S d x / 2) with hle | hle
  · exact Or.inl (by unfold t; rw [min_eq_left hle, mul_div_cancel₀ _ two_ne_zero])
  right
  have he : t = cappedRadius S d x / 2 := min_eq_right hle
  have hvk : V ⊆ K := fun y hy => (hsub y hy).1
  rw [ENNReal.ofReal_mul (mul_nonneg hc.le (sq_nonneg _)), mul_comm]
  refine (mul_le_mul_right hvol _).trans (le_trans ?_ (lintegral_mono_set hvk))
  rw [← setLIntegral_const]
  refine setLIntegral_mono' (tube_ball_measurable hs x t) fun y hy => ENNReal.ofReal_le_ofReal ?_
  have hdist := (edist_cappedRadius_le S d x y).trans hy.2.le
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff ht.le] at hdist
  exact Real.rpow_le_rpow_of_nonpos (cappedRadius_pos hs hd.1 hy.1)
    (by linarith only [(abs_le.mp hdist).1, he, ht]) (by linarith only [hη])

end RemovableSingularityLean.OneSidedCurvature
