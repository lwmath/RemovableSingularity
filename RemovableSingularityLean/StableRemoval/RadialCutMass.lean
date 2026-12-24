/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialGamma
public import RemovableSingularityLean.Weights.InitialMeasure
public import RemovableSingularityLean.Weights.BandMomentDensity
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mass left by the last cutoff

§7. The cutoff is one on the interior of the physical
band. The discarded part lies in the two end regions and the
small-radius strip, which are measured before the correction.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ


theorem radial_cut_mass
    {S : Set E3} {M : ℝ} {j : ℕ} {δ : ℕ → ℝ} {W χ : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hw : ∀ x ∈ countDomain S M δ j, 0 < W x)
    (hm : (∫ x in countCore S M δ j, W x ∂μ) = 1)
    (hlost : (∫ x in countCore S M δ j \ (countInterior S M δ j ∩ countBand M (j+1)),
      W x ∂μ) ≤ 1/2)
    (hχ : LocallyLipschitzOn S χ) (hb : ∀ x ∈ S, χ x ∈ Icc (0:ℝ) 1)
    (hi : ∀ x ∈ countInterior S M δ j, χ x = 1)
    (hz : ∀ x ∈ S, x ∉ countCore S M δ j → χ =ᶠ[𝓝[S] x] fun _ => 0) :
    let u := fun x => χ x^2 * W x
    IntegrableOn u S μ ∧ 1/2 ≤ (∫ x in S, u x ∂μ) ∧ (∫ x in S, u x ∂μ) ≤ 1 := by
  intro u
  let V := countCore S M δ j
  let A := countInterior S M δ j ∩ countBand M (j+1)
  have hV : MeasurableSet V := count_core_measurable hs hp M δ j
  have hA : MeasurableSet A :=
    (band_interior_measurable hs hp M δ j).inter (initial_band_measurable _ _)
  have hVS : V ⊆ S := fun _ h => h.1.1
  have hu (x) (hx : x ∈ V) : 0 ≤ W x := (hw x (count_core_subset S M δ j hx)).le
  have hiW : IntegrableOn W V μ := by
    by_contra h
    exact one_ne_zero (hm.symm.trans (integral_undef h))
  have hu' (x) (hx : x ∈ V) : 0 ≤ u x ∧ u x ≤ W x := by
    obtain ⟨hl,hh⟩ := hb x (hVS hx)
    exact ⟨mul_nonneg (sq_nonneg _) (hu x hx),mul_le_of_le_one_left
      (hu x hx) (pow_le_one₀ hl hh)⟩
  have hiu : IntegrableOn u V μ := by
    have hc := ((hχ.continuousOn.mono hVS).pow 2).aestronglyMeasurable hV («μ» := μ)
    refine hiW.mono' (hc.mul hiW.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hV] with x hx
    rw [Real.norm_of_nonneg (hu' x hx).1]
    exact (hu' x hx).2
  have hsmall : (∫ x in V, W x - u x ∂μ) ≤ 1/2 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV
      (show V \ A ⊆ V from sdiff_subset) (fun x hx => by
        have ha : x ∈ A := by_contra fun h => hx.2 ⟨hx.1,h⟩
        simp [u,hi x ha.1])]
    refine (setIntegral_mono_on ((hiW.sub hiu).mono_set sdiff_subset)
      (hiW.mono_set sdiff_subset) (hV.diff hA)
      (fun x hx => sub_le_self _ (hu' x hx.1).1)).trans ?_
    exact hlost
  rw [integral_sub hiW hiu,hm] at hsmall
  have heq : (∫ x in S, u x ∂μ) = ∫ x in V, u x ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_gap_surface hs) hVS
      (fun x hx => by simp [u,(hz x hx.1 hx.2).self_of_nhdsWithin hx.1])
  have hl : 1/2 ≤ (∫ x in S, u x ∂μ) := by rw [heq]; linarith only [hsmall]
  refine ⟨?_,hl,heq.le.trans ((setIntegral_mono_on hiu hiW hV (fun x hx => (hu' x hx).2)).trans_eq hm)⟩
  by_contra h
  rw [integral_undef h] at hl
  norm_num at hl


end RemovableSingularityLean.StableRemoval
