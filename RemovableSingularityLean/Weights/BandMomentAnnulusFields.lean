/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAnnulusZ
public import RemovableSingularityLean.Weights.BandMomentArea
import RemovableSingularityLean.Weights.BandCubeRayMeasurable
import Mathlib.Tactic.Positivity

/-!
# The current field in a rescaled test

§7. On the compact support the two physical
quadratic densities are continuous. Their scaled representatives
need only agree where the test is nonzero.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Filter MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux InnerProductSpace
open scoped Topology RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

theorem band_moment_annulus_fields {S K : Set E3} {R M θ : ℝ} {j : ℕ} {δ : ℕ → ℝ}
    {W w c f : E3 → ℝ} {I : E3 → E3 → ℝ}
    (hh : ∀ x z (t : ℝ), I x (t • z) = |t| * I x z) (hs : embedded_surface S)
    (hP : ContinuousOn (fun x => joP I (x,gapBaseNormal S x x)) S)
    (hw : ∀ x ∈ countDomain S M δ j, 0 < W x)
    (hr : bandRegular E3 S (countDomain S M δ j) W) (hR : 0 < R) :
    let V := {z : E3 | R • z ∈ S} ∩ {z | 1/64 < ‖z‖ ∧ ‖z‖ < 1/4}
    let J := fun z : E3 => I ((0:E3) + R • z)
    let Z := fun y => ‖y‖⁻¹ • bandZ V w θ y
    embedded_surface V → IsCompact K → K ⊆ V →
    (∀ y ∈ K, R • y ∈ countCore S M δ j) →
    (∀ y ∈ V, c y ≠ 0 → y ∈ K ∧ w =ᶠ[𝓝[V] y] (fun z => W (R • z))) →
    (∀ y ∈ V, f y ≠ 0 → c y ≠ 0) →
    ContinuousOn f V → IntegrableOn (fluxOrdinaryEnergy V f) V μ →
      (∀ y ∈ V, c y ≠ 0 → bandZ V w θ y = bandZ S W θ (R • y) ∧
        fluxIntrinsicTensor J V y = fluxIntrinsicTensor I S (R • y)) ∧
      ContinuousOn Z {y ∈ V | f y ≠ 0} ∧
      IntegrableOn (fun y => f y^2 * ‖Z y‖^2) V μ ∧
      IntegrableOn (fun y => f y^2 * ⟪fluxIntrinsicTensor J V y (Z y),Z y⟫) V μ := by
  intro V J Z hv hK hV hU he hf hc hE
  have hm := measurableSet_gap_surface hv
  have hD (y) (hy : y ∈ K) := count_core_subset S M δ j (hU y hy)
  have heq (y) (hy : y ∈ V) (hne : c y ≠ 0) :
      bandZ V w θ y = bandZ S W θ (R • y) ∧
      fluxIntrinsicTensor J V y = fluxIntrinsicTensor I S (R • y) := by
    obtain ⟨hk,he'⟩ := he y hy hne
    have hu := hD y hk
    exact band_moment_annulus_z (I := I) (hh _) hs hR θ hv hy (hw _ hu)
      (band_regular_within hs hu.1.1 hu.1.2.1 hr hu) he'
  let X := fun y : E3 => R • y
  let L := fun y => ‖y‖⁻¹ • bandZ S W θ (X y)
  let P := fun y => joP I (X y,gapBaseNormal S (X y) (X y))
  have hX : ContinuousOn X K := (continuous_id.const_smul R).continuousOn
  have hL : ContinuousOn L K :=
    (continuousOn_id.norm.inv₀ (fun y hy => (lt_trans (by norm_num : (0:ℝ) < 1/64)
      (hV hy).2.1).ne')).smul ((band_cube_weight_continuous hs hw hr θ).2.comp hX hD)
  have hP' : ContinuousOn P K := hP.comp hX (fun _ h => (hV h).1)
  have hi : IntegrableOn (fun y => f y^2) V μ := by
    refine hE.mono' ((hc.pow 2).aestronglyMeasurable hm) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    unfold fluxOrdinaryEnergy
    exact (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right
      (sq_nonneg _))).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hu {u : E3 → ℝ} (h : ContinuousOn u K) :
      IntegrableOn (fun y => f y^2 * u y) V μ := by
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn h
    have ha : IntegrableOn (fun y => f y^2 * u y) K μ :=
      (hi.mono_set hV).mul_bdd (h.aestronglyMeasurable hK.measurableSet)
        ((ae_restrict_mem hK.measurableSet).mono fun _ h => hB _ h)
    refine ((integrable_indicator_iff hK.measurableSet).mpr ha).integrableOn.congr ?_
    filter_upwards [ae_restrict_mem hm] with y hy
    by_cases h : y ∈ K
    · exact indicator_of_mem h _
    have hz : f y = 0 := Classical.byContradiction fun hn => h (he y hy (hf y hy hn)).1
    simp [indicator_of_notMem h,hz]
  have hz : ContinuousOn Z {y ∈ V | f y ≠ 0} := by
    refine (hL.mono (show {y ∈ V | f y ≠ 0} ⊆ K from
      fun _ h => (he _ h.1 (hf _ h.1 h.2)).1)).congr ?_
    intro y hy
    simp only [Z,L,X,(heq y hy.1 (hf y hy.1 hy.2)).1]
  refine ⟨heq,hz,(hu (hL.norm.pow 2)).congr_fun ?_ hm,
    (hu ((hP'.clm_apply hL).clm_apply hL)).congr_fun ?_ hm⟩
  · intro y hy
    by_cases h : f y = 0
    · simp [h]
    simp only [Pi.pow_apply,Z,L,X,(heq y hy (hf y hy h)).1]
  intro y hy
  by_cases h : f y = 0
  · simp [h]
  obtain ⟨hz,ht⟩ := heq y hy (hf y hy h)
  simp only [Z,hz,ht]
  simp only [fluxIntrinsicTensor,fluxTensor,toDual_symm_apply,L,X,P]

end RemovableSingularityLean.Weights
