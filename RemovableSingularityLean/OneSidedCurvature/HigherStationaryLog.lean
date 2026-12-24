/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherStationaryFields
public import RemovableSingularityLean.OneSidedCurvature.HigherLogTest
import RemovableSingularityLean.OneSidedCurvature.HigherTestSquare
import RemovableSingularityLean.OneSidedCurvature.HigherLocal
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.NormNum

/-!
# The logarithmic energy bound from stationarity

§4. The flux and its divergence are constructed from
the stationary graph itself. The same logarithmic gradient works
for every cutoff and exponent and has the prescribed weak coordinate
formula in every projected chart. No orientability is required.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "E" => ENNReal.ofReal
local notation "D" => fderiv ℝ
local notation "B" => ball (0 : E3) 1

theorem higher_stationary_log_data_uniform {l : ℝ} (hl : 0 < l)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3},
      embedded_surface S → proper_in S U → IsOpen U → U ⊆ closedBall 0 (1 / 2) →
      stationary F S U →
      ∃ L : E3 → E3,
        let μ := surfaceMeasure E3
        let V := higherSurfaceV F S
        (∀ A : HigherFluxChart F S, ∀ᵐ z ∂μ.restrict (S ∩ A.O), L z = A.L z) ∧
        ∀ η ∈ Ioo (0 : ℝ) 1, ∀ ζ : E3 → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
          tsupport ζ ⊆ U → (∀ x, 0 ≤ ζ x) →
          μ (S ∩ tsupport ζ) < ⊤ ∧ MemLp L 2 (μ.restrict (S ∩ tsupport ζ)) ∧
          let G := gapBaseGradient S ζ
          E η * (∫⁻ x in S ∩ U, E (V x ^ η * ζ x ^ 2 * ‖L x‖ ^ 2) ∂μ) ≤
            E C * (∫⁻ x in S ∩ U, E (V x ^ (2 + η) * ζ x ^ 2) ∂μ) +
            E (C * η⁻¹) * (∫⁻ x in S ∩ U, E (V x ^ η * ‖G x‖ ^ 2) ∂μ) := by
  obtain ⟨c,M,hc,hM,h⟩ := higher_stationary_fields hl hJ₀
  obtain ⟨C,hC,hlog⟩ := higher_log_test hc hM
  refine ⟨C,hC,?_⟩
  intro F hb hh hf hell hjoint
    S U hs hp ho hU hstat
  obtain ⟨L,Y,f,hrep,ht,hbds⟩ := h hb hh hf hell hjoint hs (.of_open ho hp.1 hstat)
  refine ⟨L,fun A => (hrep A).mono fun _ hz => hz.1,?_⟩
  intro η hη ζ hz hk hu hn
  have hsub : U ⊆ ball (0 : E3) (1 / 2) := by
    rw [← interior_closedBall _ (by norm_num : (1 : ℝ) / 2 ≠ 0)]
    exact interior_maximal hU ho
  have hku := inter_subset_inter (Subset.refl S) (hu.trans hsub)
  obtain ⟨hm,hL,hY,hf',ha⟩ := hbds _ hku (hp.isCompact_inter hk hu)
  have hv := (continuousOn_higherSurfaceV hs hh hf).mono
    (hku.trans (inter_subset_inter (Subset.refl S) (ball_subset_ball (by norm_num))))
  refine ⟨hm,hL,?_⟩
  refine hlog hη.1 hη.2 hs hp hz hk hu hn hm hv hL hY hf' ha ?_
  refine higher_test_square hs hp hz hk hu ?_
  intro x hx
  obtain ⟨O,hO,hxO,hψ⟩ := ht x (hku hx)
  exact ⟨O,hO,hxO,hψ η⟩

/-- Specialization to one integrand by compactness. -/
theorem higher_stationary_log_data {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S U : Set E3},
      embedded_surface S → proper_in S U → IsOpen U → U ⊆ closedBall 0 (1 / 2) →
      stationary F S U →
      ∃ L : E3 → E3,
        let μ := surfaceMeasure E3
        let V := higherSurfaceV F S
        (∀ A : HigherFluxChart F S, ∀ᵐ z ∂μ.restrict (S ∩ A.O), L z = A.L z) ∧
        ∀ η ∈ Ioo (0 : ℝ) 1, ∀ ζ : E3 → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
          tsupport ζ ⊆ U → (∀ x, 0 ≤ ζ x) →
          μ (S ∩ tsupport ζ) < ⊤ ∧ MemLp L 2 (μ.restrict (S ∩ tsupport ζ)) ∧
          let G := gapBaseGradient S ζ
          E η * (∫⁻ x in S ∩ U, E (V x ^ η * ζ x ^ 2 * ‖L x‖ ^ 2) ∂μ) ≤
            E C * (∫⁻ x in S ∩ U, E (V x ^ (2 + η) * ζ x ^ 2) ∂μ) +
            E (C * η⁻¹) * (∫⁻ x in S ∩ U, E (V x ^ η * ‖G x‖ ^ 2) ∂μ) := by
  obtain ⟨R,hR,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := higher_stationary_log_data_uniform hl hR
  exact ⟨C,hC,h hb hh hf hell hjet⟩


theorem higher_stationary_log {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S U : Set E3},
      embedded_surface S → proper_in S U → IsOpen U → U ⊆ closedBall 0 (1 / 2) →
      stationary F S U →
      ∃ L : E3 → E3,
        let μ := surfaceMeasure E3
        let V := higherSurfaceV F S
        (∀ A : HigherFluxChart F S, ∀ᵐ z ∂μ.restrict (S ∩ A.O), L z = A.L z) ∧
        ∀ η ∈ Ioo (0 : ℝ) 1, ∀ ζ : E3 → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
          tsupport ζ ⊆ U → (∀ x, 0 ≤ ζ x) →
          let G := gapBaseGradient S ζ
          E η * (∫⁻ x in S ∩ U, E (V x ^ η * ζ x ^ 2 * ‖L x‖ ^ 2) ∂μ) ≤
            E C * (∫⁻ x in S ∩ U, E (V x ^ (2 + η) * ζ x ^ 2) ∂μ) +
            E (C * η⁻¹) * (∫⁻ x in S ∩ U, E (V x ^ η * ‖G x‖ ^ 2) ∂μ) := by
  obtain ⟨C,hC,h⟩ := higher_stationary_log_data hl hb hh hf hell
  refine ⟨C,hC,?_⟩
  intro S U hs hp ho hU hstat
  obtain ⟨L,hA,hlog⟩ := h hs hp ho hU hstat
  exact ⟨L,hA,fun η hη ζ hz hk hu hn => (hlog η hη ζ hz hk hu hn).2.2⟩

end RemovableSingularityLean.OneSidedCurvature
