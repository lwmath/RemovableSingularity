/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherSurface
public import RemovableSingularityLean.OneSidedCurvature.HigherEnergy
public import RemovableSingularityLean.OneSidedCurvature.MassWeightedInterior
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import RemovableSingularityLean.OneSidedCurvature.HigherStationaryLog
import RemovableSingularityLean.OneSidedCurvature.HigherStabilityTest
import RemovableSingularityLean.OneSidedCurvature.HigherLocal
import RemovableSingularityLean.OneSidedCurvature.HigherStationaryTest
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.NormNum

/-!
# Higher integrability and the inverse moment under the stability inequality

§2 and §4. Use the same representative
of the logarithmic derivative in both tests. The only stability input
is the unweighted inequality on compact ambient C¹ speeds.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

open MeasureTheory

local notation "E" => ENNReal.ofReal
local notation "B" => ball (0 : E3) 1
local notation "O" => ball (0 : E3) (1 / 4)

variable {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)

theorem higher_from_stability_uniform {l J₀ : ℝ} (hl : 0 < l) (hJ₀ : 0 < J₀)
    {Cs : ℝ} (hCs : 0 < Cs) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioo 0 η₀, ∃ M : ℝ, 0 < M ∧
      ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
      tubeChordBounds F J₀ →
      ∀ {S U : Set E3},
        let μ := surfaceMeasure E3
        let κ := gapBaseCurvature S
        let q := 2 + η
        embedded_surface S → proper_in S U → IsOpen U → U ⊆ closedBall 0 (1 / 2) →
        stationary F S U →
        (∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (∫ x in S ∩ U, κ x ^ 2 * φ x ^ 2 ∂μ) ≤
            Cs * (∫ x in S ∩ U, ‖gapBaseGradient S φ x‖ ^ 2 + φ x ^ 2 ∂μ)) →
        ∀ u : E3 → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U → (∀ x, 0 ≤ u x) →
          (∫⁻ x in S ∩ U, E ((1 + κ x) ^ q * u x ^ q) ∂μ) ≤
            E M * (∫⁻ x in S ∩ U, E (‖gapBaseGradient S u x‖ ^ q + u x ^ q) ∂μ) := by
  obtain ⟨C,hC,hlog⟩ := higher_stationary_log_data_uniform hl hJ₀
  obtain ⟨_,_,_,_,hchart⟩ := higher_stationary_test hl hJ₀
  obtain ⟨c,A,hc,hA,hframe⟩ := higher_surface_bounds_uniform hl hJ₀
  let D := max c⁻¹ A
  have hD : 0 < D := hA.trans_le (le_max_right _ _)
  obtain ⟨η₀,h₀,h₁,h⟩ := higher_from_tested hC hCs hD
  refine ⟨η₀,h₀,h₁,?_⟩
  intro η hη
  obtain ⟨M,hM,hhi⟩ := h η hη
  refine ⟨M,hM,?_⟩
  intro F hb hh hf hell hjoint
    S U μ κ q hs hp ho hu hstat hstab
  have hlocal := massStationary.of_open ho hp.1 hstat
  obtain ⟨L,hL,hest⟩ := hlog hb hh hf hell hjoint hs hp ho hu hstat
  have hsub : U ⊆ ball (0 : E3) (1 / 2) := by
    rw [← interior_closedBall _ (by norm_num : (1 : ℝ) / 2 ≠ 0)]
    exact interior_maximal hu ho
  refine hhi (V := higherSurfaceV F S) (L := L) hs hp ho ?_ ?_
  · intro x hx
    obtain ⟨hv,hlow,hup⟩ := hframe hb hh hf hell hjoint hs hlocal x hx.1 (hu hx.2)
    have hn := zero_le_one.trans hv
    refine ⟨?_, hup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg zero_le_one (RemovalCriteria.gapBaseCurvature_nonneg S x)))⟩
    exact ((le_inv_mul_iff₀ hc).mpr hlow).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  intro ζ hz hk hu' hn G
  obtain ⟨hm,hLp,hfirst⟩ := hest η ⟨hη.1,hη.2.trans_le h₁⟩ ζ hz hk hu' hn
  have hku := inter_subset_inter (Subset.refl S) (hu'.trans hsub)
  have hv := (continuousOn_higherSurfaceV hs hh hf).mono
    (hku.trans (inter_subset_inter (Subset.refl S) (ball_subset_ball (by norm_num))))
  refine ⟨hfirst,higher_stability_test hCs hη.1 hs hp hz hk hu' hL hm hLp hv ?_ ?_ hstab⟩
  · exact fun x hx => zero_lt_one.trans_le (hframe hb hh hf hell hjoint hs hlocal x hx.1 (hu (hu' hx.2))).1
  intro x hx
  obtain ⟨A,_,ha,_⟩ := hchart hb hh hf hell hjoint hs hlocal hx.1 (hku hx).2
  exact ⟨A,ha ▸ A.mem⟩

include hl hb hh hf hell in
theorem higher_from_stability {Cs : ℝ} (hCs : 0 < Cs) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioo 0 η₀, ∃ M : ℝ, 0 < M ∧
      ∀ {S U : Set E3},
        let μ := surfaceMeasure E3
        let κ := gapBaseCurvature S
        let q := 2 + η
        embedded_surface S → proper_in S U → IsOpen U → U ⊆ closedBall 0 (1 / 2) →
        stationary F S U →
        (∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (∫ x in S ∩ U, κ x ^ 2 * φ x ^ 2 ∂μ) ≤
            Cs * (∫ x in S ∩ U, ‖gapBaseGradient S φ x‖ ^ 2 + φ x ^ 2 ∂μ)) →
        ∀ u : E3 → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U → (∀ x, 0 ≤ u x) →
          (∫⁻ x in S ∩ U, E ((1 + κ x) ^ q * u x ^ q) ∂μ) ≤
            E M * (∫⁻ x in S ∩ U, E (‖gapBaseGradient S u x‖ ^ q + u x ^ q) ∂μ) := by
  obtain ⟨J₀,hJ₀,hjoint⟩ := tube_chord_bounds_exists hf
  obtain ⟨η₀,h₀,h₁,h⟩ := higher_from_stability_uniform hl hJ₀ hCs
  refine ⟨η₀,h₀,h₁,?_⟩
  intro η hη
  obtain ⟨M,hM,hhi⟩ := h η hη
  exact ⟨M,hM,hhi hb hh hf hell hjoint⟩

include hl hb hh hf hell in
theorem higher_inverse_of_stability {Cs : ℝ} (hCs : 0 < Cs) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ δ ∈ Ioo 0 η₀,
      ∀ {K U : Set E3} {d : ℝ}, IsCompact K → IsOpen U → K ⊆ U ∩ O →
      U ⊆ closedBall 0 (1 / 2) → 0 < d →
      ∃ M : ℝ, 0 < M ∧ ∀ {S W : Set E3},
        let μ := surfaceMeasure E3
        let κ := gapBaseCurvature S
        embedded_surface S → stationary F S U → proper_in S U → S ∩ W ⊆ K →
        (∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (∫ x in S ∩ U, κ x ^ 2 * φ x ^ 2 ∂μ) ≤
            Cs * (∫ x in S ∩ U, ‖gapBaseGradient S φ x‖ ^ 2 + φ x ^ 2 ∂μ)) →
        (∫⁻ x in S ∩ W, E (cappedRadius S d x ^ (-(2 + δ))) ∂μ) ≤ E M * μ (S ∩ U) := by
  obtain ⟨η₀,h₀,h₁,h⟩ := higher_from_stability hl hb hh hf hell hCs
  refine ⟨η₀,h₀,h₁,?_⟩
  intro δ hδ K U d hK ho hku hu hd
  obtain ⟨η,hδη,hη⟩ := exists_between hδ.2
  obtain ⟨T,hT,hhi⟩ := h η ⟨hδ.1.trans hδη,hη⟩
  obtain ⟨M,hM,hm⟩ := unweighted_of_higher hl hb hh hf hell hK ho hku hd hδ.1 hδη hT.le
  refine ⟨M,hM,?_⟩
  intro S W μ κ hs hstat hp hw hstab
  exact hm hs (.of_open ho hp.1 hstat) hp hw (hhi hs hp ho hu hstat hstab)

end RemovableSingularityLean.OneSidedCurvature
