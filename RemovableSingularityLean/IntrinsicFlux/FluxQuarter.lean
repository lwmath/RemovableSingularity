/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCells
public import RemovableSingularityLean.OneSidedCurvature.MassGaussBound
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith

/-!
# Gauss curvature on the last quarter of a shifted ray

§5. The comparison s ≤ 5d₀/4 at the endpoint puts
the last quarter-length inside the intrinsic half-radius ball there.
Only unit speed is needed on the segment.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

theorem flux_last_quarter {S : Set E3} {γ V : ℝ → E3} {d T s : ℝ}
    (hs : embedded_surface S) (hd : 0 < d) (ht : s / 4 ≤ T) (hs' : 0 < s)
    (hu : s ≤ 5 / 4 * R S d (γ T)) (hγ : ∀ t ∈ Icc 0 T, MassUnitAt S γ V t) :
    ∀ t ∈ Icc (T - s/4) T, -(8 / s^2) ≤ massGauss S (γ t) := by
  intro t h
  have ht0 : 0 ≤ t := (sub_nonneg.mpr ht).trans h.1
  have htT := (hγ T ⟨ht0.trans h.2,le_rfl⟩).1
  have hxt := (hγ t ⟨ht0,h.2⟩).1
  have hdist : D S (γ T) (γ t) ≤ E (R S d (γ T) / 2) := by
    have hh := mass_unit_distance (γ := fun r => γ (r - -t)) (V := fun r => V (r - -t))
      (sub_nonneg.mpr h.2) (fun u h' => MassUnitAt.shift (hγ _ ⟨by linarith only [h'.1,ht0],
        by linarith only [h'.2]⟩))
    simp only [sub_neg_eq_add,zero_add,sub_add_cancel] at hh
    rw [intrinsicEDist_comm]
    exact hh.trans (ENNReal.ofReal_le_ofReal (by linarith only [h.1,hu,hs']))
  have hb := gapBaseCurvature_le_of_intrinsicEDist_le_half hs hd htT hxt hdist
  have hnon := RemovalCriteria.gapBaseCurvature_nonneg S (γ t)
  have hc : gapBaseCurvature S (γ t) * s ≤ 5 / 2 := by
    linarith only [mul_le_mul_of_nonneg_left hu hnon,
      (le_div_iff₀ (cappedRadius_pos hs hd htT)).mp hb]
  have hq := pow_le_pow_left₀ (mul_nonneg hnon hs'.le) hc 2
  rw [mul_pow] at hq
  have hg := mass_gauss_abs_le hs hxt
  have hb' : gapBaseCurvature S (γ t) ^ 2 ≤ 8 / s ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hs')).mpr (by linarith only [hq])
  linarith only [hb', (abs_le.mp hg).1, sq_nonneg (gapBaseCurvature S (γ t))]

end RemovableSingularityLean.IntrinsicFlux
