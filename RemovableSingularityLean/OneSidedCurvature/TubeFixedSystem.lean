/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedEquation
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedChart
import RemovableSingularityLean.OneSidedCurvature.TubeSideDilation
import Mathlib.Tactic.Positivity

/-!
# A single rescaled equation for both sheets

§2 and §6. Choose the coefficient bounds before
the surface and the parameters. Each of the actual profiles in
this frame is a solution with the same integrand on the unit disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem tube_fixed_system (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target) :
    ∃ l : ℝ, 0 < l ∧
    ∀ {T Ω : Set E3}, embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {c e : E3} {i : Plane →ₗᵢ[ℝ] E3} {a : ℝ},
    0 < a → 2 * a ≤ 1 → closedBall c (2 * a) ⊆ Ω ∩ k →
    ‖e‖ = 1 → (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) →
    let F := fun y n => chartIntegrand φ G (c + (2 * a) • y,n)
    (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) ∧
    (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) ∧
    (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) ∧
    (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (Function.uncurry F) (x,n)‖ ≤ l⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ l⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ l⁻¹) ∧
    (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) ∧
    ∀ u : Plane → ℝ, tubeWallUnit T c e a i u → |u 0| ≤ 1 / 16 →
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 12) →
    let L := fun p : Plane × ℝ × Plane =>
      F (0 + (1 / 2:ℝ) • (i p.1 + p.2.1 • e)) (e - i p.2.2)
    let J := fun y => (y,u y,gradient u y)
    (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 u y) ∧
    (∀ y ∈ ball 0 1, ‖fderiv ℝ u y‖ ≤ 1 / 4) ∧
    (∀ y ∈ ball 0 1, 0 + (1 / 2:ℝ) • (i y + u y • e) ∈ B) ∧
    ∀ y ∈ ball 0 1, (∑ k, fderiv ℝ (fun z => fderiv ℝ L (J z) (0,0,basis k)) y (basis k)) =
      fderiv ℝ L (J y) (0,1,0) := by
  obtain ⟨l,hl,hscale⟩ := tube_fixed_chart he hs hG hk hsub
  refine ⟨l,hl,?_⟩
  intro T Ω hT hp hstat hstable c e i t ht ht' hball hn hi F
  let a := 2 * t
  have ha : a ∈ Ioc (0:ℝ) 1 := ⟨mul_pos zero_lt_two ht,ht'⟩
  let A := fun y : E3 => c + a • y
  have hc (y) (hy : y ∈ B) : A y ∈ Ω ∩ k := by
    apply hball
    rw [mem_closedBall,dist_eq_norm]
    unfold A
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.1.le]
    exact mul_le_of_le_one_right ha.1.le (mem_ball_zero_iff.mp hy).le
  obtain ⟨hb,hh,hf,hd,hell⟩ := hscale c a ha (fun y hy => (hc y hy).2)
  obtain ⟨hsurf,_,hstation,_⟩ := tube_side_dilation (c := c) hT hp hstat hstable ha.1
    (isOpen_ball (x := (0:E3)) (ε := 1)) (by rintro _ ⟨y,hy,rfl⟩; exact (hc y hy).1)
  refine ⟨hb,hh,hf,hd,hell,?_⟩
  intro u hu hu0 hdu
  exact tube_fixed_equation hl hb hh hf ht hn hi hu hu0 hdu hsurf hstation

end RemovableSingularityLean.OneSidedCurvature
