/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherGraphEquation
public import RemovableSingularityLean.LocalGeometry.TangentHeight
public import RemovableSingularityLean.LocalGeometry.JOWeakNormal
import RemovableSingularityLean.LocalGeometry.GBWeakGraph
import RemovableSingularityLean.LocalGeometry.GBJet
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weak third derivatives on an unscaled tangent graph

§2 and §4. Apply the linear interior theorem to the
equation on a stationary patch. The C² hypothesis suffices for the
initial slope and Hessian control on a small disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1
local notation "B" => ball (0 : Plane)

variable {F : E3 → E3 → ℝ} {S : Set E3} {l : ℝ}

/-- The eight weak third derivatives have the index order used for the
weak normal. No differentiability of the classical Hessian is assumed. -/
theorem higher_graph_thirds (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w)
    (hs : embedded_surface S) (hst : massStationary F S)
    {x n : E3} {I : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {H r R p : ℝ}
    (hr : 0 < r) (hrR : r < R) (hp : 1 < p) (hH : 0 ≤ H)
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, I w⟫ = 0)
    (hc : ∀ y ∈ B R, ContDiffAt ℝ 2 u y)
    (hd : ∀ y ∈ B R, ‖D u y‖ ≤ 4 / 3)
    (hhess : ∀ y ∈ B R, ‖D (D u) y‖ ≤ H)
    (hX : let X := tangentGraph x I n u
          ∀ y ∈ B R, X y ∈ S ∩ ball 0 (1 / 2) ∧ X '' B R ∈ 𝓝[S] (X y)) :
    ∃ g : Fin 2 → Fin 2 → Fin 2 → Plane → ℝ,
      (∀ i j k, MemLp (g i j k) (ENNReal.ofReal p) (volume.restrict (B r))) ∧
      ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
        ∀ i j k, (∫ y in B r, g i j k y * φ y) =
          -(∫ y in B r, D (D u) y (e i) (e j) * D φ y (e k)) := by
  obtain ⟨M, hM, hsize, hlip⟩ := white_coefficient_bounds hf
  let W := fun a : ℝ => Set.prod (closedBall (0 : E3) (1 / 2))
    (closedBall (0 : E3) a ⊓ Set.ofPred (fun z : E3 => 1 ≤ ‖z‖))
  have hsub : W 2 ⊆ W 3 := fun _ hz =>
    ⟨hz.1, closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 3) hz.2.1, hz.2.2⟩
  obtain ⟨hK, hHK, hc'⟩ := graphbound_coefficients hl hH hM hh hf
    (fun z hz => hsize z (hsub hz)) (fun z hz w hw => hlip z (hsub hz) w (hsub hw)) hell
  have hpos (y) (hy : y ∈ B R) : ‖x + (1 : ℝ) • (I y + u y • n)‖ ≤ 1 / 2 := by
    rw [one_smul]
    exact (mem_ball_zero_iff.mp (hX y hy).1.2).le
  obtain ⟨ha, he, hA, _, hL⟩ := hc' x n 1 R I u one_pos le_rfl hn hi hc hd hhess hpos
  have heq := higher_graph_equation hl hb hh hf hs hst (q := x) (t := 1) one_pos hn hi hc
    (fun y hy => closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)
      (mem_closedBall_zero_iff.mpr (hpos y hy))) (by
        simp only [one_smul]
        exact fun y hy => ⟨(hX y hy).1.1, (hX y hy).2⟩)
  obtain ⟨C, _, hlin⟩ := graphbound_linear_interior (γ := 1 / 2) hr hrR
    (by positivity : 0 < l / 48) (lt_of_lt_of_le (by norm_num) hK) hp
    (by norm_num) (by norm_num)
  obtain ⟨_, hthird⟩ := hlin _ _ u hc (fun y hy => (hhess y hy).trans hHK) ha he hA hL heq
  dsimp only at hthird
  choose g hg _ hw using hthird
  exact ⟨g, hg, fun φ hφ hk ht i j k => hw i j k φ hφ hk ht⟩

end RemovableSingularityLean.OneSidedCurvature
