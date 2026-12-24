/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassAnnulusPatch
public import RemovableSingularityLean.LocalGeometry.TSNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Annular inverse moments in the punctured unit ball

§2 and §6. Proper embeddedness gives a continuous
unit normal on the surface. For small radii the closed enlarged
annulus stays inside the punctured ball.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal RealInnerProductSpace

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)} : Set E3)

theorem mass_annulus_punctured {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ δ ∈ Ioo (0 : ℝ) η₀,
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ {S : Set E3} {R : ℝ},
    let V := {x : E3 | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R}
    let W := {x : E3 | R/4 < ‖x‖ ∧ ‖x‖ < 4*R}
    embedded_surface S → proper_in S P₀ →
    stationary F S P₀ → stable F S P₀ → 0 < R → R ≤ ρ →
    (∫⁻ x in S ∩ V, E (relativeCurvatureRadius S x ^ (-(2 + δ))) ∂μ) ≤ E C * μ (S ∩ W) ∧
      E C * μ (S ∩ W) < ⊤ := by
  obtain ⟨η, hη, hη', h⟩ := mass_annulus_patch hl hb hh hf hell
  refine ⟨η, hη, hη', ?_⟩
  intro δ hδ
  obtain ⟨C, ρ, hC, hρ, hbound⟩ := h δ hδ
  refine ⟨C, min ρ (1/8), hC, by positivity, ?_⟩
  intro S R V W hs hp hstat hstable hr hr'
  obtain ⟨N, _, hN, hn⟩ := ts_normal hs hp
  refine hbound hs hp hstat hstable (fun _ _ _ _ =>
    ⟨N, hN.mono inter_subset_left, fun y hy => hn y hy.1⟩) hr (le_min_iff.mp hr').1 ?_
  intro x hx
  refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
  · linarith only [hx.2, (le_min_iff.mp hr').2]
  · exact norm_pos_iff.mp (by linarith only [hr, hx.1])

end RemovableSingularityLean.OneSidedCurvature
