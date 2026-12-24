/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabInterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Interior Hessian bounds for the wall graphs

§4. Use the same unit disk estimate for each stationary
graph. Boundedness on a smaller closed disk justifies taking the
real supremum of the Hessian norm.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

open MeasureTheory

/-- Scalar graph in the indicated units, relatively open in the given surface. -/
@[expose] def tubeWallUnit (S : Set E3) (q n : E3) (t : ℝ)
    (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ) : Prop :=
  let g := fun y => q + t • (i y + u y • n)
  (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 u y) ∧ (∀ y ∈ ball 0 1, ‖fderiv ℝ u y‖ ≤ 2) ∧
  ∀ y ∈ ball 0 1, g y ∈ S ∧ g '' ball 0 1 ∈ 𝓝[S] (g y)

/-- The normalized Hessian and its Hölder modulus on an interior disk. -/
@[expose] def tubeWallBounds (u : Plane → ℝ) (r γ C : ℝ) : Prop :=
  let T := fderiv ℝ (fderiv ℝ u)
  (∀ x ∈ ball 0 r, ‖T x‖ ≤ C) ∧
  ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, ‖T x - T y‖ ≤ C * dist x y ^ γ

theorem tube_wall_interior {l L r γ : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hr' : r < 1) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
    ∀ (S : Set E3), embedded_surface S → ∀ U : Set E3, IsOpen U → U ⊆ Ω → S ⊆ U →
      stationary F S U →
    ∀ (q n : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      tubeWallUnit S q n t i u → tubeWallBounds u r γ C := by
  obtain ⟨C,hC,h⟩ := tube_slab_interior hl hL 2 hr hr' one_lt_two hγ hγ'
  refine ⟨C,hC,?_⟩
  intro F hb hh hf hu hell S hs U ho hU hsub hstat q n t i u ht ht' hn hi hunit
  obtain ⟨hc,hd,hg⟩ := hunit
  obtain ⟨_,_,_,_,hmod,hbound⟩ := h F hb hh hf hu hell S hs U ho hU hstat q n t i u ht ht'
    hn hi hc hd (fun y hy => hsub (hg y hy).1) hg
  refine ⟨?_,hmod⟩
  let D := ball (0 : Plane) r
  let T := fderiv ℝ (fderiv ℝ u)
  have hc' : ContinuousOn (fun x => ‖T x‖) (closedBall 0 r) := by
    intro x hx
    have hu' := hc x (closedBall_subset_ball hr' hx)
    exact ((hu'.fderiv_right (m := 1) (by decide)).fderiv_right
      (m := 0) (by decide)).continuousAt.norm.continuousWithinAt
  have hb' : BddAbove (range fun x : D => ‖T x‖) := by
    refine ((isCompact_closedBall _ _).image_of_continuousOn hc').bddAbove.mono ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨x,ball_subset_closedBall x.2,rfl⟩
  intro x hx
  refine (le_ciSup hb' (⟨x,hx⟩ : D)).trans (le_trans ?_ hbound)
  apply le_add_of_le_of_nonneg
  · apply le_add_of_nonneg_left
    repeat' first | exact lpNorm_nonneg | apply Finset.sum_nonneg; intro _ _ |
      apply Real.iSup_nonneg; intro _ | exact norm_nonneg _ | exact abs_nonneg _ | apply add_nonneg
  · exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by positivity


end RemovableSingularityLean.OneSidedCurvature
