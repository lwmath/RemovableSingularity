/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandDisks
public import RemovableSingularityLean.Weights.InitialRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The disks lie inside the previous moment region

§6. Keep 98 units of log radius at either end of
the preceding band. Compare the physical radii intrinsically across
each disk, after using ambient comparison at the hit itself.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

@[expose] noncomputable def countInterior (S : Set E3) (M : ℝ) (δ : ℕ → ℝ)
    (i : ℕ) : Set E3 :=
  {z ∈ S ∩ initialBand M (-(100*i) - 98) |
    i = 0 ∨ 2 * bandCutoff (δ i*M) < relativeCurvatureRadius S z}

theorem band_disk_window {S : Set E3} {M L : ℝ} {i : ℕ} {x y : E3}
    (hp : proper_in S P₀) (hx : x ∈ countBand M (i+1)) (hy : y ∈ S)
    (hcut : bandCutoff L / 10 < relativeCurvatureRadius S x)
    (hr : |‖y‖ / ‖x‖ - 1| ≤ 1 / 4)
    (hc : |cappedRadius S (‖y‖ / 100) y / cappedRadius S (‖x‖ / 100) x - 1| ≤ 1 / 4) :
    let s := cappedRadius S (‖x‖ / 100) x
    ∀ z ∈ bandDisk S y s, z ∈ initialBand M (-(100*i) - 98) ∧
      bandCutoff L / 20 < relativeCurvatureRadius S z ∧
      s / 2 ≤ cappedRadius S (‖z‖ / 100) z ∧ cappedRadius S (‖z‖ / 100) z ≤ 2*s := by
  intro s z hz
  obtain ⟨hn,hl,hu⟩ := hx
  have hpL : 0 < bandCutoff L := exp_pos _
  rw [relativeCurvatureRadius,lt_div_iff₀ hn] at hcut
  have hs : 0 < s := (by positivity : 0 < bandCutoff L / 10 * ‖x‖).trans hcut
  have hs' : s ≤ ‖x‖ / 100 := cappedRadius_le_cap (by positivity) S x
  have hd := (edist_le_intrinsicEDist S y z).trans_lt hz.2
  rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff (by positivity),dist_eq_norm] at hd
  have hd' := abs_lt.mp ((abs_norm_sub_norm_le y z).trans_lt hd)
  have hlo : 1/2 ≤ ‖z‖ / ‖x‖ := (le_div_iff₀ hn).mpr (by
    linarith only [hd'.2,hs',hs,(le_div_iff₀ hn).mp (show (3:ℝ)/4 ≤ ‖y‖ / ‖x‖ by linarith only [(abs_le.mp hr).1])])
  have hhi : ‖z‖ / ‖x‖ ≤ 4/3 := (div_le_iff₀ hn).mpr (by
    linarith only [hd'.1,hs',hs,(div_le_iff₀ hn).mp (sub_le_iff_le_add.mp (abs_le.mp hr).2)])
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr (hp.1 hz.1).2
  have hh := (initial_radius_lipschitz hp hy hz.1).trans_lt hz.2
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hh
  have hl' : 3/4 * s ≤ cappedRadius S (‖y‖ / 100) y :=
    (le_div_iff₀ hs).mp (by linarith only [(abs_le.mp hc).1])
  have hu' : cappedRadius S (‖y‖ / 100) y ≤ 5/4 * s :=
    (div_le_iff₀ hs).mp (by linarith only [(abs_le.mp hc).2])
  refine ⟨⟨hnz,?_⟩,?_,by linarith only [(abs_lt.mp hh).2,hl',hs],
    by linarith only [(abs_lt.mp hh).1,hu',hs]⟩
  · have hpos := div_pos hnz hn
    have h₁ := Real.log_le_sub_one_of_pos hpos
    have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have h₃ : (‖z‖ / ‖x‖)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith only [hlo])
    rw [Real.log_inv,Real.log_div hnz.ne' hn.ne'] at h₂
    rw [Real.log_div hnz.ne' hn.ne'] at h₁
    unfold logRadius at hl hu ⊢
    rw [Nat.cast_succ] at hl hu
    exact ⟨by linarith only [h₁,hhi,hl],by linarith only [h₂,h₃,hu]⟩
  rw [relativeCurvatureRadius,lt_div_iff₀ hnz]
  linarith only [hcut,(abs_lt.mp hh).2,hl',hs,
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp hhi) hpL.le]

end RemovableSingularityLean.Weights
