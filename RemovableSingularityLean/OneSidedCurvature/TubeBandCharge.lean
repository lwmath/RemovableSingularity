/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBandPaths
import RemovableSingularityLean.LocalGeometry.MinDistance
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import RemovableSingularityLean.OneSidedCurvature.TubeBandCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Every competitor on the upper sheet pays the required cost

§6. A putative smaller cost gives a short path by
the infimum definition of intrinsic distance. Its reverse lift
stays within the allowed margin at the base endpoint. No
minimizer or connectedness assumption is used.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry RemovalCriteria
open scoped ENNReal NNReal

theorem tube_band_charge {T : Set E3} {x y : E3} {σ ξ K R : ℝ}
    (hσ : 0 < σ) (hξ : 0 < ξ) (hs : σ ≤ cappedRadius T (R / 100) x)
    (hpath : tubeBandPaths T x y σ ξ (1 + ξ).toNNReal (tubeNormalStep T K))
    (hcurv : ∀ p ∈ T, intrinsicEDist T x p ≤ ENNReal.ofReal ((1 - ξ) * σ) →
      ∀ q ∈ T, tubeNormalStep T K p q → gapBaseCurvature T q ≤ gapBaseCurvature T p + ξ / σ) :
    ∀ z ∈ T, ENNReal.ofReal ((1 - 2 * ξ) * σ) ≤ intrinsicEDist T y z +
      ENNReal.ofReal (1 / (1 + gapBaseCurvature T z)) := by
  intro z hz
  let a := (1 - 2 * ξ) * σ
  let b := 1 / (1 + gapBaseCurvature T z)
  have hk := gapBaseCurvature_nonneg T z
  have hb : 0 < b := one_div_pos.mpr (by positivity)
  by_contra! h
  have hshort : intrinsicEDist T y z < ENNReal.ofReal (a - b) := by
    rw [ENNReal.ofReal_sub _ hb.le]
    exact lt_of_not_ge (fun hh => h.not_ge (tsub_le_iff_right.mp hh))
  obtain ⟨t,γ,ht,ht',hγ,hend,hm,hl⟩ := exists_short_path_of_intrinsicEDist_lt hshort
  have hta : t ≤ a := ht'.le.trans (sub_le_self _ hb.le)
  obtain ⟨η,hη,hT,hLip,hrel⟩ := hpath.2 t ⟨ht,hta⟩ γ hγ hm hl
  have hp := right_mem_Icc.mpr ht
  have hpair := hrel t hp
  rw [hend] at hpair
  have hdist := intrinsicEDist_le_of_lipschitzOnWith ht hT hLip
  rw [hη,Real.coe_toNNReal _ (by positivity)] at hdist
  have hmar : (1 + ξ) * t ≤ (1 - ξ) * σ := by
    unfold a at hta
    have hh : t ≤ σ := hta.trans (mul_le_of_le_one_left hσ.le (by linarith only [hξ]))
    linarith only [hta,mul_le_mul_of_nonneg_left hh hξ.le]
  have hc := hcurv _ (hT hp) (hdist.trans (ENNReal.ofReal_le_ofReal hmar)) z hz hpair
  have hbase := (ENNReal.ofReal_le_ofReal hs).trans
    ((ofReal_cappedRadius_le (hT hp) (R / 100) x).trans (add_le_add_left hdist _))
  have hk' := gapBaseCurvature_nonneg T (η t)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hbase
  have H := tube_band_cost hσ hξ hk' hk ht hbase hc
  change _ ≤ t + b at H
  unfold a at ht'
  linarith only [ht',H,mul_pos hξ hσ]

end RemovableSingularityLean.OneSidedCurvature
