/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
import RemovableSingularityLean.OneSidedCurvature.HigherWeakEntries
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.NormNum

/-!
# Weak entries on overlapping curvature charts

§4. Weak uniqueness gives the same symmetry and zero
trace for the derivatives as for the centered tensor. Pull these
identities through a change of coordinates using its nonvanishing
Jacobian, allowing either sign.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory
open scoped ENNReal ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : Plane)
local notation "D" => fderiv ℝ

variable {Φ : Plane → Plane} {p : Plane} {ρ t c : ℝ}

local notation "W" => ball p ρ

/-- Pull a set of full measure back to an overlap disk. No measurability
of the predicate is required. -/
theorem higher_ae_transition {P : Plane → Prop}
    (hΦ : ∀ y ∈ W, ContDiffAt ℝ 1 Φ y) (hinj : InjOn Φ W) (hmap : MapsTo Φ W (B t))
    (hc : 0 < c) (hdet : ∀ y ∈ W, c ≤ |(D Φ y).det|)
    (hp : ∀ᵐ z ∂volume.restrict (B t), P z) :
    ∀ᵐ y ∂volume.restrict W, P (Φ y) := by
  let J := fun y => ENNReal.ofReal |(D Φ y).det|
  have hd : ∀ y ∈ W, HasFDerivWithinAt Φ (D Φ y) W y := fun y hy =>
    ((hΦ y hy).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have he : ((volume.restrict W).withDensity J).map Φ = volume.restrict (Φ '' W) :=
    map_withDensity_abs_det_fderiv_eq_addHaar volume measurableSet_ball.nullMeasurableSet hd hinj
  have hm : AEMeasurable Φ (volume.restrict W) := ContinuousOn.aemeasurable
    (fun y hy => (hΦ y hy).continuousAt.continuousWithinAt) measurableSet_ball
  have hJ : AEMeasurable J (volume.restrict W) :=
    aemeasurable_ofReal_abs_det_fderivWithin volume measurableSet_ball hd
  have h : ∀ᵐ z ∂((volume.restrict W).withDensity J).map Φ, P z := by
    rw [he]
    exact hp.filter_mono (ae_mono (Measure.restrict_mono_set _ hmap.image_subset))
  have hh := ae_of_ae_map (hm.mono_ac (withDensity_absolutelyContinuous _ J)) h
  filter_upwards [(ae_withDensity_iff' hJ).mp hh, ae_restrict_mem measurableSet_ball] with y hy hy'
  exact hy (ENNReal.ofReal_ne_zero_iff.mpr (hc.trans_le (hdet y hy')))

namespace HigherFluxChart

variable {F : E3 → E3 → ℝ} {S : Set E3} (A : HigherFluxChart F S)

/-- Both coordinate derivatives of the tensor are trace free and symmetric
on one common set of full measure. -/
theorem weak_entries :
    ∀ᵐ y ∂volume.restrict (B A.R), ∀ k, A.dT y k =
      !![A.dT y k 0 0, A.dT y k 0 1; A.dT y k 0 1, -A.dT y k 0 0] := by
  refine higher_weak_entries (T := A.T) (dT := A.dT) (by norm_num : (1 : ℝ≥0∞) ≤ 4) ?_ A.weak
  intro y hy
  exact (A.graph y hy).2.2.2.2.2.2.2.2.2.2.1

/-- The selected weak derivatives retain the two-entry form almost
everywhere in the coordinates of the other chart. -/
theorem weak_entries_comp
    (hΦ : ∀ y ∈ W, ContDiffAt ℝ 1 Φ y) (hinj : InjOn Φ W) (hmap : MapsTo Φ W (B A.r))
    (hc : 0 < c) (hdet : ∀ y ∈ W, c ≤ |(D Φ y).det|) :
    ∀ᵐ y ∂volume.restrict W, ∀ k, A.dT (Φ y) k =
      !![A.dT (Φ y) k 0 0, A.dT (Φ y) k 0 1; A.dT (Φ y) k 0 1, -A.dT (Φ y) k 0 0] :=
  higher_ae_transition hΦ hinj (hmap.mono_right (ball_subset_ball A.hrR.le)) hc hdet
    A.weak_entries

end HigherFluxChart

end RemovableSingularityLean.OneSidedCurvature
