/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandDiskWindow
public import RemovableSingularityLean.Weights.BandDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An intrinsic ball inside the counting domain

§6. Intrinsic Lipschitz control preserves half the physical radius.
The ambient distance bound keeps the log radius within one unit of the
center and preserves the weaker relative curvature cutoff.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Metric OneSidedCurvature

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_interior_ball {S : Set E3} {x z : E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hx : x ∈ countInterior S M δ i) (hz : z ∈ S)
    (hd : intrinsicEDist S x z < ENNReal.ofReal (cappedRadius S (‖x‖ / 100) x / 16384)) :
    z ∈ countDomain S M δ i ∧
      cappedRadius S (‖x‖ / 100) x / 2 ≤ cappedRadius S (‖z‖ / 100) z := by
  obtain ⟨⟨hx, hn, hl, hu⟩, hcut⟩ := hx
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr (hp.1 hz).2
  have hr := cappedRadius_pos hs (by positivity : 0 < ‖x‖ / 100) hx
  have hcap := cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x
  have hh := (initial_radius_lipschitz hp hx hz).trans_lt hd
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hh
  have hrz : cappedRadius S (‖x‖ / 100) x / 2 ≤ cappedRadius S (‖z‖ / 100) z := by
    linarith only [hr, (abs_lt.mp hh).2]
  have hdist := (edist_le_intrinsicEDist S x z).trans_lt hd
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity), dist_eq_norm] at hdist
  obtain ⟨h₁, h₂⟩ := abs_lt.mp ((abs_norm_sub_norm_le x z).trans_lt hdist)
  have hzx : ‖z‖ ≤ 2 * ‖x‖ := by linarith only [h₁, hcap, hn]
  refine ⟨⟨⟨hz, hnz, ?_⟩, ?_⟩, hrz⟩
  · have hxz : ‖x‖ / ‖z‖ ≤ 2 := (div_le_iff₀ hnz).mpr (by linarith only [h₂, hcap, hn])
    have hxz' := log_le_sub_one_of_pos (div_pos hn hnz)
    have hzx' := log_le_sub_one_of_pos (div_pos hnz hn)
    rw [log_div hn.ne' hnz.ne'] at hxz'
    rw [log_div hnz.ne' hn.ne'] at hzx'
    unfold logRadius at hl hu ⊢
    exact ⟨by linarith only [hl, hzx', (div_le_iff₀ hn).mpr hzx],
      by linarith only [hu, hxz', hxz]⟩
  refine hcut.imp_right fun h => ?_
  have hpos : 0 < bandCutoff (δ i * M) := exp_pos _
  rw [relativeCurvatureRadius, lt_div_iff₀ hn] at h
  rw [relativeCurvatureRadius, lt_div_iff₀ hnz]
  linarith only [h, hrz, mul_le_mul_of_nonneg_left hzx hpos.le, mul_pos hpos hn]

end RemovableSingularityLean.Weights
