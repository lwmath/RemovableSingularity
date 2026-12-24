/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherGraphChart
public import RemovableSingularityLean.OneSidedCurvature.HigherGraphWeak
import Mathlib.Tactic.NormNum

/-!
# Tangent charts for the weak curvature computation

§4. The same unscaled chart is normal at zero, covers
a neighborhood in the given surface, and has the weak third derivatives
required for the upward normal on a smaller disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter Topology LocalGeometry FiniteGenus
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1
local notation "B" => ball (0 : Plane)

variable {F : E3 → E3 → ℝ} {S : Set E3} {l : ℝ} {x : E3}

/-- An actual C² stationary surface has a tangent graph with all eight
weak third derivatives in L⁴. The projection is fixed and unscaled. -/
theorem higher_weak_graph (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w)
    (hs : embedded_surface S) (hstat : massStationary F S)
    (hx : x ∈ S) (hx' : x ∈ ball (0 : E3) (1 / 2)) :
    ∃ (n : E3) (I : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ) (r R : ℝ)
      (g : Fin 2 → Fin 2 → Fin 2 → Plane → ℝ),
      let X := tangentGraph x I n u
      let Q := I.toContinuousLinearMap.adjoint
      0 < r ∧ r < R ∧ ‖n‖ = 1 ∧ (∀ w, ⟪n, I w⟫ = 0) ∧ u 0 = 0 ∧ D u 0 = 0 ∧
      X 0 = x ∧ normal_chart S x n X ∧
      (∀ y ∈ B R, ContDiffAt ℝ 2 u y) ∧ (∀ y ∈ B R, ContDiffAt ℝ 2 X y) ∧
      (∀ y ∈ B R, X y ∈ S ∩ ball 0 (1 / 2) ∧ Q (X y - x) = y ∧
        ∀ V ∈ 𝓝 y, X '' V ∈ 𝓝[S] (X y)) ∧
      (∀ i j k, MemLp (g i j k) 4 (volume.restrict (B r))) ∧
      ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
        ∀ i j k, (∫ y in B r, g i j k y * φ y) =
          -(∫ y in B r, D (D u) y (e i) (e j) * D φ y (e k)) := by
  obtain ⟨n, I, u, R, H, hR, hH, hn, hi, hu₀, hd₀, hX₀, hchart, hu, hX, hd, hhess, hm⟩ :=
    higher_graph_disk hs hx hx'
  obtain ⟨g, hg, hw⟩ := higher_graph_thirds hl hb hh hf hell hs hstat (x := x)
    (half_pos hR) (half_lt_self hR) (by norm_num : (1 : ℝ) < 4) hH hn hi hu hd hhess
    (fun y hy => ⟨(hm y hy).1, (hm y hy).2.2 _ (isOpen_ball.mem_nhds hy)⟩)
  rw [show ENNReal.ofReal (4 : ℝ) = 4 by norm_num] at hg
  exact ⟨n, I, u, R / 2, R, g, half_pos hR, half_lt_self hR, hn, hi, hu₀, hd₀, hX₀,
    hchart, hu, hX, hm, hg, hw⟩

end RemovableSingularityLean.OneSidedCurvature
