/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFromStability
import RemovableSingularityLean.OneSidedCurvature.HigherAbsorb
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import RemovableSingularityLean.OneSidedCurvature.HigherPatchStability
import RemovableSingularityLean.OneSidedCurvature.WeightTest
import Mathlib.Tactic.Linarith
import RemovableSingularityLean.OneSidedCurvature.WeightMass
import Mathlib.Tactic.Ring

/-!
# Weighted curvature and the small-radius estimate from tilt

§4. Reduce both estimates to the weighted tilt
on one larger compact set. The exponent is chosen before the margins
and the constants use only the cap and the available width,
independently of the compact window and height shift.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria MeasureTheory
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "B" => ball (0 : E3) 1
local notation "O" => ball (0 : E3) (1 / 4)

theorem weight_from_tilt {l : ℝ} (hl : 0 < l)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioo 0 η₀, ∀ {p d r : ℝ},
      0 < p → 0 < d → 0 < r →
      ∃ C A a : ℝ, 0 < C ∧ 0 < A ∧ 0 < a ∧
      ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
      tubeChordBounds F J₀ →
      ∀ {K U : Set E3}, IsCompact K → IsOpen U → cthickening r K ⊆ U ∩ O →
      U ⊆ closedBall 0 (1 / 2) →
      ∃ T : Set E3, IsCompact T ∧ K ⊆ T ∧ T ⊆ cthickening r K ∧
        ∀ {S : Set E3} {H f : E3 → ℝ},
          let μ := surfaceMeasure E3
          let s := 2 + η
          let R := (∫⁻ x in S ∩ T, E (H x ^ (-p) * (f x / H x) ^ s) ∂μ) +
            (∫⁻ x in S ∩ U, E (H x ^ (-p)) ∂μ)
          embedded_surface S → proper_in S U → stationary F S U → stable F S U →
          (∀ V : Set E3, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
            ∃ N : E3 → E3, ContinuousOn N (S ∩ V) ∧
              ∀ y ∈ S ∩ V, euclideanUnitNormal S y (N y)) →
          (∀ x ∈ S, 0 < H x) → (∀ x ∈ S, ContDiffAt ℝ 1 H x) →
          (∀ x ∈ S, ‖gapBaseGradient S H x‖ ≤ 2 * f x) →
          (∫⁻ x in S ∩ K, E (H x ^ (-p) * gapBaseCurvature S x ^ s) ∂μ) ≤ E C * R ∧
          ∀ t ∈ Ioc 0 a,
            (∫⁻ x in {x ∈ S ∩ K | cappedRadius S d x < t}, E (H x ^ (-p)) ∂μ) ≤
              E (A * t ^ s) * R := by
  obtain ⟨Cs,hCs,hstab⟩ := higher_stability_of_stable_uniform hl hJ₀
  obtain ⟨η₀,h₀,h₁,h⟩ := higher_from_stability_uniform hl hJ₀ hCs
  refine ⟨η₀,h₀,h₁,?_⟩
  intro η hη p d r hp hd hr
  obtain ⟨M,hM,hhi⟩ := h η hη
  have hsp := add_pos zero_lt_two hη.1
  obtain ⟨D,hD,htest⟩ := weight_test hp hsp hr
  obtain ⟨A,τ,hA,hτ,htail⟩ := mass_weighted_window_uniform hl hJ₀
    (lt_add_of_pos_right 2 hη.1)
  let C := (M + 1) * D
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,A * C,min (r/3) (min d τ),hC,mul_pos hA hC,by positivity,?_⟩
  intro F hb hh hf hell hjoint
    K U hk ho hku hu
  have hL := hku.trans inter_subset_left
  have hsub := (self_subset_cthickening K).trans hL
  obtain ⟨T,hT,hkt,ht,htest'⟩ := htest hk ho hL
  refine ⟨T,hT,hkt,ht,?_⟩
  intro S H f μ s R hs hpr hstat hstable hor hH hh' hf'
  obtain ⟨u,hc,hkc,huc,hn,he,hr⟩ := htest' hs hpr hH hh' hf'
  have hg := hhi hb hh hf hell hjoint hs hpr ho hu hstat (hstab hb hh hf hell hjoint hs hpr ho hu hstat hstable hor) u hc hkc huc hn
  have hb' : (∫⁻ x in S ∩ U, massEnergy S s u x ∂μ) ≤ E C * R := by
    refine (weight_mass hs ho hc hn hM hsp hg).trans ?_
    unfold C R
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ M + 1),mul_assoc,mul_add (E D)]
    exact mul_le_mul_right hr _
  refine ⟨(weight_curvature hs hk hsub hn he).trans hb',?_⟩
  intro t ht'
  obtain ⟨ht₁,htd,htτ⟩ := show t ≤ r/3 ∧ t ≤ d ∧ t ≤ τ by
    simpa only [le_min_iff] using ht'.2
  have htail' := htail hb hh hf hell hjoint (V := K) hs (.of_open ho hpr.1 hstat) hpr ho hk.cthickening hku
    (fun x hx => (closedBall_subset_closedBall (by linarith only [ht₁] : 3*t ≤ r)).trans
      (closedBall_subset_cthickening hx.2 r)) ht'.1 htd htτ u
    (fun _ _ => hc.contDiffAt.contDiffWithinAt)
  have heq : (∫⁻ x in {x ∈ S ∩ K | cappedRadius S d x < t}, E (H x ^ (-p)) ∂μ) =
      ∫⁻ x in {x ∈ S ∩ K | cappedRadius S d x < t}, E (|u x| ^ s) ∂μ := by
    apply lintegral_congr_ae
    apply ae_restrict_of_ae_restrict_of_subset (show {x ∈ S ∩ K | cappedRadius S d x < t} ⊆
      S ∩ K from fun _ hx => hx.1)
    filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).inter hk.measurableSet)]
      with x hx
    rw [abs_of_nonneg (hn x),he x hx]
  rw [heq,mul_right_comm A C,ENNReal.ofReal_mul (mul_nonneg hA.le
    (Real.rpow_nonneg ht'.1.le s)),mul_assoc]
  refine htail'.trans (mul_le_mul_right ?_ _)
  exact (lintegral_mono_set (inter_subset_inter_right S hL)).trans hb'

end RemovableSingularityLean.OneSidedCurvature
