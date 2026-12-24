/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedSection
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedChart
import RemovableSingularityLean.OneSidedCurvature.TubeSideDilation
import Mathlib.Tactic.Positivity

/-!
# Interior regularity for both profiles of the new disk

§6. Work in a ball of twice the graph scale. The full
profile is then stationary in a unit ball and the estimates in
graph coordinates are uniform in the iteration parameters.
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

theorem tube_fixed_bounds (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {T Ω : Set E3}, embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {c e : E3} {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {a : ℝ},
    0 < a → 2 * a ≤ 1 → closedBall c (2 * a) ⊆ Ω ∩ k →
    ‖e‖ = 1 → (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) →
    tubeWallUnit T c e a i u → |u 0| ≤ 1 / 16 →
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 12) →
    tubeWallBounds u (4 / 5) α C := by
  obtain ⟨l,hl,hscale⟩ := tube_fixed_chart he hs hG hk hsub
  obtain ⟨C,hC,hbound⟩ := tube_wall_interior hl (inv_pos.mpr hl)
    (by norm_num : (0:ℝ) < 4 / 5) (by norm_num) hα.1 hα.2
  refine ⟨C,hC,?_⟩
  intro T Ω hT hp hstat hstable c e i u t ht ht' hball hn hi hu hu0 hdu
  let a := 2 * t
  have ha : a ∈ Ioc (0:ℝ) 1 := ⟨mul_pos zero_lt_two ht,ht'⟩
  let A := fun y : E3 => c + a • y
  let S := (A ⁻¹' T) ∩ B
  let F := fun y n => chartIntegrand φ G (A y,n)
  have hc (y) (hy : y ∈ B) : A y ∈ Ω ∩ k := by
    apply hball
    rw [mem_closedBall,dist_eq_norm]
    unfold A
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.1.le]
    exact mul_le_of_le_one_right ha.1.le (mem_ball_zero_iff.mp hy).le
  obtain ⟨hb,hh,hf,hd,hell⟩ := hscale c a ha (fun y hy => (hc y hy).2)
  obtain ⟨hsurf,_,hstation,_⟩ := tube_side_dilation (c := c) hT hp hstat hstable ha.1
    (isOpen_ball (x := (0:E3)) (ε := 1)) (by rintro _ ⟨y,hy,rfl⟩; exact (hc y hy).1)
  have hu' := (tube_fixed_section ht hn hi hu hu0 hdu).2
  exact hbound F hb hh hf hd hell S hsurf B isOpen_ball (Subset.refl B)
    inter_subset_right hstation 0 e (1 / 2) i u (by norm_num) (by norm_num)
    hn (fun z => (hi _).mpr ⟨z,rfl⟩) hu'

end RemovableSingularityLean.OneSidedCurvature
