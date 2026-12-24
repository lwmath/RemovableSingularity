/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherSurface
public import RemovableSingularityLean.OneSidedCurvature.HigherEnergy
public import RemovableSingularityLean.OneSidedCurvature.MassWeightedInterior
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Positivity

/-!
# The inverse moment from the two weak tests

§4. The comparison constants for the
actual scalar V and the range of admissible exponents are chosen
before the patch. The two estimates on compactly supported tests
remain explicit, including the same field L in both.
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

include hl hb hh hf hell in
theorem higher_inverse_of_tests {C Cs : ℝ} (hC : 0 < C) (hCs : 0 < Cs) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioo 0 η₀, ∀ δ ∈ Ioo 0 η,
      ∀ {K U : Set E3} {d : ℝ}, IsCompact K → IsOpen U → K ⊆ U ∩ O →
      U ⊆ closedBall 0 (1 / 2) → 0 < d →
      ∃ M : ℝ, 0 < M ∧ ∀ {S W : Set E3} {L : E3 → E3},
        let V := higherSurfaceV F S
        let μ := surfaceMeasure E3
        let κ := gapBaseCurvature S
        let q := 2 + η
        embedded_surface S → stationary F S U → proper_in S U → S ∩ W ⊆ K →
        (∀ ζ : E3 → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
          (∀ x, 0 ≤ ζ x) →
          let G := gapBaseGradient S ζ
          E η * (∫⁻ x in S ∩ U, E (V x ^ η * ζ x ^ 2 * ‖L x‖ ^ 2) ∂μ) ≤
            E C * (∫⁻ x in S ∩ U, E (V x ^ q * ζ x ^ 2) ∂μ) +
            E (C * η⁻¹) * (∫⁻ x in S ∩ U, E (V x ^ η * ‖G x‖ ^ 2) ∂μ) ∧
          (∫⁻ x in S ∩ U, E (κ x ^ 2 * (V x ^ (η / 2) * ζ x) ^ 2) ∂μ) ≤
            E Cs * (∫⁻ x in S ∩ U, E (V x ^ η *
              (‖(η / 2 * ζ x) • L x + G x‖ ^ 2 + ζ x ^ 2)) ∂μ)) →
        (∫⁻ x in S ∩ W, E (cappedRadius S d x ^ (-(2 + δ))) ∂μ) ≤ E M * μ (S ∩ U) := by
  obtain ⟨c,A,hc,hA,hframe⟩ := higher_surface_bounds hl hb hh hf hell
  let D := max c⁻¹ A
  have hD : 0 < D := hA.trans_le (le_max_right _ _)
  obtain ⟨η₀,h₀,h₁,h⟩ := higher_from_tested hC hCs hD
  refine ⟨η₀,h₀,h₁,?_⟩
  intro η hη δ hδ K U d hK ho hku hu hd
  obtain ⟨T,hT,hhi⟩ := h η hη
  obtain ⟨M,hM,hm⟩ := unweighted_of_higher hl hb hh hf hell hK ho hku hd hδ.1 hδ.2 hT.le
  refine ⟨M,hM,?_⟩
  intro S W L V μ κ q hs hstat hp hw ht
  have hlocal := massStationary.of_open ho hp.1 hstat
  refine hm hs hlocal hp hw (hhi (V := V) (L := L) hs hp ho ?_ ht)
  intro x hx
  obtain ⟨hv,hlow,hup⟩ := hframe hs hlocal x hx.1 (hu hx.2)
  have hn := zero_le_one.trans hv
  refine ⟨?_, hup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (add_nonneg zero_le_one (RemovalCriteria.gapBaseCurvature_nonneg S x)))⟩
  exact ((le_inv_mul_iff₀ hc).mpr hlow).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)

end RemovableSingularityLean.OneSidedCurvature
