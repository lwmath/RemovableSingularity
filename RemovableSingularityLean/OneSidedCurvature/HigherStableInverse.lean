/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFromStability
public import RemovableSingularityLean.OneSidedCurvature.HigherPatchStability

/-!
# Inverse moment on a stable patch with orientable windows

§2 and §4. The exponent is chosen before the open
region and interior compact set. The moment constant is chosen before
the surface and the orientations on its interior windows.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria MeasureTheory
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "B" => ball (0 : E3) 1
local notation "O" => ball (0 : E3) (1 / 4)

theorem higher_inverse_of_stable {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ δ ∈ Ioo 0 η₀,
      ∀ {K U : Set E3} {d : ℝ}, IsCompact K → IsOpen U → K ⊆ U ∩ O →
      U ⊆ closedBall 0 (1 / 2) → 0 < d →
      ∃ M : ℝ, 0 < M ∧ ∀ {S W : Set E3},
        let μ := surfaceMeasure E3
        embedded_surface S → stationary F S U → proper_in S U → S ∩ W ⊆ K →
        stable F S U →
        (∀ V : Set E3, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
          ∃ N : E3 → E3, ContinuousOn N (S ∩ V) ∧
            ∀ y ∈ S ∩ V, euclideanUnitNormal S y (N y)) →
        (∫⁻ x in S ∩ W, E (cappedRadius S d x ^ (-(2 + δ))) ∂μ) ≤ E M * μ (S ∩ U) := by
  obtain ⟨Cs,hCs,hstab⟩ := higher_stability_of_stable hl hb hh hf hell
  obtain ⟨η₀,h₀,h₁,h⟩ := higher_inverse_of_stability hl hb hh hf hell hCs
  refine ⟨η₀,h₀,h₁,?_⟩
  intro δ hδ K U d hK ho hku hu hd
  obtain ⟨M,hM,hm⟩ := h δ hδ hK ho hku hu hd
  refine ⟨M,hM,?_⟩
  intro S W μ hs hstat hp hw hstable hor
  exact hm hs hstat hp hw (hstab hs hp ho hu hstat hstable hor)

end RemovableSingularityLean.OneSidedCurvature
