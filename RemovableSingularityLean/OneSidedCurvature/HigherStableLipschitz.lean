/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLipschitz
public import RemovableSingularityLean.OneSidedCurvature.HigherPatchStability

/-!
# Higher integrability on a stable patch with orientable windows

§4. For fixed F the constants precede the surface and
the choices of orientation. A test has compact support relative to S.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria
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
theorem higher_lipschitz_of_stable :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioo 0 η₀, ∃ M : ℝ, 0 < M ∧
      ∀ {S U : Set E3},
        let μ := surfaceMeasure E3
        let κ := gapBaseCurvature S
        let q := 2 + η
        embedded_surface S → proper_in S U → IsOpen U → U ⊆ closedBall 0 (1 / 2) →
        stationary F S U →
        stable F S U →
        (∀ V : Set E3, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
          ∃ N : E3 → E3, ContinuousOn N (S ∩ V) ∧
            ∀ y ∈ S ∩ V, euclideanUnitNormal S y (N y)) →
        ∀ u : E3 → ℝ, (∃ C, LipschitzOnWith C u S) → HasCompactSupport (S.domRestrict u) →
          (∀ x ∈ S, 0 ≤ u x) →
          (∫⁻ x in S ∩ U, E ((1 + κ x) ^ q * u x ^ q) ∂μ) ≤
            E M * (∫⁻ x in S ∩ U, E (‖gapBaseGradient S u x‖ ^ q + u x ^ q) ∂μ) := by
  obtain ⟨Cs,hCs,hstab⟩ := higher_stability_of_stable hl hb hh hf hell
  obtain ⟨η₀,h₀,h₁,h⟩ := higher_lipschitz hl hb hh hf hell hCs
  refine ⟨η₀,h₀,h₁,?_⟩
  intro η hη
  obtain ⟨M,hM,hhi⟩ := h η hη
  refine ⟨M,hM,?_⟩
  intro S U μ κ q hs hp ho hu hstat hstable hor
  exact hhi hs hp ho hu hstat (hstab hs hp ho hu hstat hstable hor)

end RemovableSingularityLean.OneSidedCurvature
