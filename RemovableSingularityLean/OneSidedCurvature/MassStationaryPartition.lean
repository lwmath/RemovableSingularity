/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassStationary
public import RemovableSingularityLean.OneSidedCurvature.MassSum
public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
import RemovableSingularityLean.OneSidedCurvature.TubeCenterCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two-sided curvature window in each cell

§4 in a stationary patch. The relative core radius is common to
all integrands with the same ellipticity and joint derivative bounds.
The nearest-center cells used for the tail estimate themselves contain
the closed disks on which both curvature bounds hold. The scale needs
only the cap, the numerical bound and the stated three-radius margin.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry MeasureTheory
open scoped ENNReal RealInnerProductSpace

local notation "B" => ball (0 : E3) 1
local notation "O" => ball (0 : E3) (1 / 4)

theorem mass_stationary_partition_uniform {l : ℝ} (hl : 0 < l) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
      tubeChordBounds F R →
      ∀ {S U V K : Set E3} {d t : ℝ},
        let κ := gapBaseCurvature S
        let δ := intrinsicEDist S
        embedded_surface S → massStationary F S → proper_in S U →
        IsOpen U → IsCompact K → K ⊆ U ∩ O →
        (∀ x ∈ S ∩ V, closedBall x (3 * t) ⊆ K) → 0 < t → t ≤ d → t < 1 / 8 →
          ∃ (C : Set E3) (rank : E3 → ℕ), let D := massCell S C rank t
            C.Finite ∧ C ⊆ S ∩ K ∧ (C.Pairwise fun x y => ENNReal.ofReal t ≤ δ x y) ∧
            C.PairwiseDisjoint D ∧
            {x ∈ S ∩ V | cappedRadius S d x < t} ⊆ ⋃ z ∈ C, D z ∧
            (⋃ z ∈ C, D z) = {x ∈ S | ∃ z ∈ C, δ x z < ENNReal.ofReal (2 * t)} ∧
            (∀ z ∈ C, MeasurableSet (D z) ∧ D z ⊆ S ∩ K ∧ 1 / (2 * t) < κ z ∧
              ∀ y ∈ S, δ z y ≤ ENNReal.ofReal (1 / (8 * κ z)) →
                y ∈ D z ∧ κ y ≤ 2 * κ z) ∧
            (∀ z ∈ C, c / κ z < t / 4 ∧
              ∀ y ∈ S, δ z y ≤ ENNReal.ofReal (c / κ z) →
                y ∈ D z ∧ κ z / 2 ≤ κ y ∧ κ y ≤ 2 * κ z) ∧
            ∀ (μ : Measure E3) (W G : E3 → ℝ≥0∞) (A : ℝ≥0∞),
              (∀ z ∈ C, (∫⁻ x in D z, W x ∂μ) ≤ A * ∫⁻ x in D z, G x ∂μ) →
              (∫⁻ x in {x ∈ S ∩ V | cappedRadius S d x < t}, W x ∂μ) ≤
                A * ∫⁻ x in S ∩ K, G x ∂μ := by
  obtain ⟨c,hc,hc',hcore⟩ := tube_center_core hl hR
  refine ⟨c,hc,hc',?_⟩
  intro F hb hh hf hell hjet S U V K d t κ δ hs hstat hp ho hK hru hw ht htd h₁
  have hKU : K ⊆ U := hru.trans inter_subset_left
  obtain ⟨C,rank,hc,hck,hs',hdis,hcov,hcell⟩ :=
    mass_partition hs hp ho hK hKU hw ht htd (h₁.le.trans (by norm_num))
  have htail : {x ∈ S ∩ V | cappedRadius S d x < t} ⊆ ⋃ z ∈ C, massCell S C rank t z :=
    fun _ hx => hcov ⟨⟨hx.1.1,hx.1⟩,hx.2⟩
  refine ⟨C,rank,hc,hck,hs',hdis,htail,?_,hcell,?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp hx
      exact ⟨h.1,z,hz,(intrinsicEDist_comm S x z).trans_lt h.2.1⟩
    · rintro ⟨hx,z,hz,h⟩
      obtain ⟨w,hw,hcell⟩ := massCell_cover hc hx hz h rank
      exact mem_iUnion₂.mpr ⟨w,hw,hcell⟩
  · intro z hz
    obtain ⟨_,hsub,hq,hmax⟩ := hcell z hz
    have hlarge : 1 < κ z * (2 * t) := (div_lt_iff₀ (by positivity)).mp hq
    have hQ : 4 < κ z := by
      refine lt_of_mul_lt_mul_right ?_ (by positivity : 0 ≤ 2 * t)
      linarith only [hlarge, h₁]
    have hq₀ : 0 < κ z := by linarith only [hQ]
    have hmax' (x) (hx : x ∈ S) (he : δ z x ≤ ENNReal.ofReal (1 / (8 * κ z))) :=
      And.intro (hsub (hmax x hx he).1) (hmax x hx he).2
    obtain ⟨hzS,hzK⟩ := hck hz
    have hmin := hcore hb hh hf hell hjet hs hstat hzS (mem_ball_zero_iff.mp (hru hzK).2) hQ
      (hp.isCompact_inter hK hKU) inter_subset_left hmax'
    refine ⟨(div_lt_iff₀ hq₀).mpr (by linarith only [hc',hlarge]),?_⟩
    intro y hy hyd
    have hr : c / κ z ≤ 1 / (8 * κ z) := by
      exact (div_le_div_of_nonneg_right hc' hq₀.le).trans_eq (by ring)
    obtain ⟨hm,hb'⟩ := hmax y hy (hyd.trans (ENNReal.ofReal_le_ofReal hr))
    exact ⟨hm,hmin y hy hyd,hb'⟩
  · intro μ W G A hbound
    let D := massCell S C rank t
    have hm (z) (hz : z ∈ C) : MeasurableSet (D z) := (hcell z hz).1
    have hsub : (⋃ z ∈ C, D z) ⊆ S ∩ K := by
      intro x hx
      obtain ⟨z, hz, hx'⟩ := mem_iUnion₂.mp hx
      exact (hcell z hz).2.1 hx'
    calc
      _ ≤ ∫⁻ x in ⋃ z ∈ C, D z, W x ∂μ := lintegral_mono_set htail
      _ ≤ A * ∫⁻ x in ⋃ z ∈ C, D z, G x ∂μ := by
        rw [lintegral_biUnion hc.countable hm hdis, lintegral_biUnion hc.countable hm hdis,
          ← ENNReal.tsum_mul_left]
        exact tsum_le_tsum fun z => hbound z z.property
      _ ≤ _ := mul_le_mul_right (lintegral_mono_set hsub) A

theorem mass_stationary_partition {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧
      ∀ {S U V K : Set E3} {d t : ℝ},
        let κ := gapBaseCurvature S
        let δ := intrinsicEDist S
        embedded_surface S → massStationary F S → proper_in S U →
        IsOpen U → IsCompact K → K ⊆ U ∩ O →
        (∀ x ∈ S ∩ V, closedBall x (3 * t) ⊆ K) → 0 < t → t ≤ d → t < 1 / 8 →
          ∃ (C : Set E3) (rank : E3 → ℕ), let D := massCell S C rank t
            C.Finite ∧ C ⊆ S ∩ K ∧ (C.Pairwise fun x y => ENNReal.ofReal t ≤ δ x y) ∧
            C.PairwiseDisjoint D ∧
            {x ∈ S ∩ V | cappedRadius S d x < t} ⊆ ⋃ z ∈ C, D z ∧
            (⋃ z ∈ C, D z) = {x ∈ S | ∃ z ∈ C, δ x z < ENNReal.ofReal (2 * t)} ∧
            (∀ z ∈ C, MeasurableSet (D z) ∧ D z ⊆ S ∩ K ∧ 1 / (2 * t) < κ z ∧
              ∀ y ∈ S, δ z y ≤ ENNReal.ofReal (1 / (8 * κ z)) →
                y ∈ D z ∧ κ y ≤ 2 * κ z) ∧
            (∀ z ∈ C, c / κ z < t / 4 ∧
              ∀ y ∈ S, δ z y ≤ ENNReal.ofReal (c / κ z) →
                y ∈ D z ∧ κ z / 2 ≤ κ y ∧ κ y ≤ 2 * κ z) ∧
            ∀ (μ : Measure E3) (W G : E3 → ℝ≥0∞) (A : ℝ≥0∞),
              (∀ z ∈ C, (∫⁻ x in D z, W x ∂μ) ≤ A * ∫⁻ x in D z, G x ∂μ) →
              (∫⁻ x in {x ∈ S ∩ V | cappedRadius S d x < t}, W x ∂μ) ≤
                A * ∫⁻ x in S ∩ K, G x ∂μ := by
  obtain ⟨R,hR,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨c,hc,hc',h⟩ := mass_stationary_partition_uniform hl hR
  exact ⟨c,hc,hc',h hb hh hf hell hjet⟩

end RemovableSingularityLean.OneSidedCurvature
