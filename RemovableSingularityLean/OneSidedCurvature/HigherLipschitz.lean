/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFromStability
import RemovableSingularityLean.OneSidedCurvature.HigherLipApprox
import RemovableSingularityLean.OneSidedCurvature.HigherLipschitzLimit

/-!
# Higher integrability for compactly supported Lipschitz speeds

§4. The speed only has to be nonnegative and Lipschitz
on the surface and its support there must be compact. The exponent
threshold and estimate are unchanged by this passage to the limit.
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
theorem higher_lipschitz {Cs : ℝ} (hCs : 0 < Cs) :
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
        ∀ u : E3 → ℝ, (∃ C, LipschitzOnWith C u S) → HasCompactSupport (S.domRestrict u) →
          (∀ x ∈ S, 0 ≤ u x) →
          (∫⁻ x in S ∩ U, E ((1 + κ x) ^ q * u x ^ q) ∂μ) ≤
            E M * (∫⁻ x in S ∩ U, E (‖gapBaseGradient S u x‖ ^ q + u x ^ q) ∂μ) := by
  obtain ⟨η₀,h₀,h₁,h⟩ := higher_from_stability hl hb hh hf hell hCs
  refine ⟨η₀,h₀,h₁,?_⟩
  intro η hη
  obtain ⟨M,hM,hhi⟩ := h η hη
  refine ⟨M,hM,?_⟩
  intro S U μ κ q hs hp ho hu hstat hstab u hL hc hn
  obtain ⟨v,K,C,hk,hks,hv,hz,hb',hlim⟩ := higher_lip_approx hs ho hp.1 hL hc
  exact higher_of_jet_limit hs hp ho (add_pos zero_lt_two hη.1)
    (hhi hs hp ho hu hstat hstab) hn hk hks hv hz hb' hlim

end RemovableSingularityLean.OneSidedCurvature
