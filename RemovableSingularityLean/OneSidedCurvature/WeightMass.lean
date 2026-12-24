/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFromStability
import RemovableSingularityLean.OneSidedCurvature.HigherAbsorb
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import RemovableSingularityLean.OneSidedCurvature.MassGradient
import Mathlib.Tactic.Ring

/-!
# Curvature and gradient in the same weighted energy

§4. Control the whole right side of the small radius estimate
using the same compact test as in higher integrability.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria MeasureTheory
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal

theorem weight_mass {S U : Set E3} {u : E3 → ℝ} {M s : ℝ}
    (hs : embedded_surface S) (ho : IsOpen U) (hu : ContDiff ℝ 1 u)
    (hn : ∀ x, 0 ≤ u x) (hM : 0 < M) (hsp : 0 < s) :
    let μ := surfaceMeasure E3
    let κ := gapBaseCurvature S
    let R := fun x => ‖gapBaseGradient S u x‖ ^ s + u x ^ s
    (∫⁻ x in S ∩ U, E ((1 + κ x) ^ s * u x ^ s) ∂μ) ≤
      E M * (∫⁻ x in S ∩ U, E (R x) ∂μ) →
    (∫⁻ x in S ∩ U, massEnergy S s u x ∂μ) ≤
      E (M + 1) * (∫⁻ x in S ∩ U, E (R x) ∂μ) := by
  intro μ κ R h
  have hm := (measurableSet_gap_surface hs).inter ho.measurableSet
  have hg := mass_gradient_continuous (w := u) hs (show S ∩ U ⊆ S from inter_subset_left)
    (fun _ _ => hu.contDiffAt.contDiffWithinAt)
  have hR : AEMeasurable R (μ.restrict (S ∩ U)) :=
    ((hg.rpow_const (fun _ _ => Or.inr hsp.le)).add
      (hu.continuous.continuousOn.rpow_const (fun _ _ => Or.inr hsp.le))).aemeasurable hm
  let G := fun x => (1 + κ x) ^ s * u x ^ s
  rw [ENNReal.ofReal_add hM.le zero_le_one,add_mul]
  refine le_trans ?_ (add_le_add_left h _)
  have hb (x) (_ : x ∈ S ∩ U) :
      1 * (κ x ^ s * |u x| ^ s + ‖gapBaseGradient S u x‖ ^ s) ≤ 1 * G x + 1 * R x := by
    rw [one_mul,one_mul,one_mul,abs_of_nonneg (hn x)]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (gapBaseCurvature_nonneg S x) (le_add_of_nonneg_left zero_le_one)
        hsp.le) (Real.rpow_nonneg (hn x) _))
      (le_add_of_nonneg_right (Real.rpow_nonneg (hn x) _))
  simpa only [ENNReal.ofReal_one,one_mul,massEnergy] using
    higher_lintegral_split hm zero_le_one zero_le_one zero_le_one hR hb

theorem weight_curvature {S U K : Set E3} {u H : E3 → ℝ} {s p : ℝ}
    (hs : embedded_surface S) (hk : IsCompact K) (hku : K ⊆ U) (hn : ∀ x, 0 ≤ u x)
    (he : ∀ x ∈ S ∩ K, u x ^ s = H x ^ (-p)) :
    let μ := surfaceMeasure E3
    (∫⁻ x in S ∩ K, E (H x ^ (-p) * gapBaseCurvature S x ^ s) ∂μ) ≤
      ∫⁻ x in S ∩ U, massEnergy S s u x ∂μ := by
  intro μ
  refine le_trans ?_ (lintegral_mono_set (inter_subset_inter_right S hku))
  refine setLIntegral_mono' ((measurableSet_gap_surface hs).inter hk.measurableSet) ?_
  intro x hx
  unfold massEnergy
  rw [abs_of_nonneg (hn x),he x hx,mul_comm]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))

end RemovableSingularityLean.OneSidedCurvature
