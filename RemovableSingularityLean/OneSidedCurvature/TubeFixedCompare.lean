/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedSection
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedChain
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedChart
import RemovableSingularityLean.OneSidedCurvature.TubeSideDilation
import RemovableSingularityLean.OneSidedCurvature.TubeWallEquation
import RemovableSingularityLean.OneSidedCurvature.TubeWallGap
import Mathlib.Tactic.Positivity

/-!
# Comparison to the actual central gap on the new disk

§2 and §6. Both stationary equations hold on relatively
open patches of the same rescaled surface. Their difference satisfies
the flux hypotheses of HN-D2 with constants fixed on the subchart.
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

local notation "D" => ball (0:Plane) (27 / 32)

theorem tube_fixed_compare (hN : planarFluxHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {T Ω : Set E3}, embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {c e : E3} {i : Plane →ₗᵢ[ℝ] E3} {u v : Plane → ℝ} {a : ℝ},
    a ∈ Ioc (0:ℝ) 1 → closedBall c a ⊆ Ω ∩ k →
    ‖e‖ = 1 → (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) →
    tubeWallUnit T c e a i u → tubeWallUnit T c e a i v →
    u 0 = 0 → v 0 ≤ 1 / 16 →
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4)) →
    ∀ z ∈ ball 0 (4 / 5), v z - u z ≤ C * v 0 ∧ v 0 ≤ C * (v z - u z) := by
  obtain ⟨l,hl,hscale⟩ := tube_fixed_chart he hs hG hk hsub
  obtain ⟨C,hC,hcomp⟩ := tube_fixed_chain hN
    (by positivity : 0 < l / 3 ^ 3) (by positivity : 0 < 3 * l⁻¹)
  refine ⟨C,hC,?_⟩
  intro T Ω hT hp hstat hstable c e i u v a ha hball hn hi hu hv hu0 hv0 h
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
  have hu' := (tube_fixed_section ha.1 hn hi hu (by rw [hu0,abs_zero]; norm_num)
    (fun z hz => (h z hz).1.trans (by norm_num))).1
  have hv0' : 0 < v 0 := by
    simpa only [hu0,sub_zero] using (h 0 (mem_ball_self zero_lt_one)).2.2.1
  have hv' := (tube_fixed_section ha.1 hn hi hv (by rw [abs_of_pos hv0']; exact hv0)
    (fun z hz => (h z hz).2.1)).1
  have hi' (x) := (hi _).mpr ⟨x,rfl⟩
  have hsub : D ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hSB : S ⊆ B := inter_subset_right
  have h₁ := tube_wall_equation hl hb hh hf hsurf isOpen_ball hSB (Subset.refl B)
    hstation hn hi' isOpen_ball (fun z hz => hu.1 z (hsub hz)) hu'
  have h₂ := tube_wall_equation hl hb hh hf hsurf isOpen_ball hSB (Subset.refl B)
    hstation hn hi' isOpen_ball (fun z hz => hv.1 z (hsub hz)) hv'
  let L := fun p : Plane × ℝ × Plane => F (i p.1 + p.2.1 • e) (e - i p.2.2)
  have hgap := hcomp (v - u) (wallFlux L v - wallFlux L u)
  have hL : 0 < l⁻¹ := inv_pos.mpr hl
  have H := hgap (by
    intro z hz
    refine ⟨(h z (hsub hz)).2.2.1,?_⟩
    exact tube_wall_gap hl hL hh hf (fun x hx n hn => (hd x hx n hn).2) hell hn hi'
      (hv.1 z (hsub hz)) (hu.1 z (hsub hz)) (hv' z hz).1.2 (hu' z hz).1.2
      (hv.2.1 z (hsub hz)) (hu.2.1 z (hsub hz)) (h₂ z hz) (h₁ z hz))
  simpa only [Pi.sub_apply,hu0,sub_zero] using H

end RemovableSingularityLean.OneSidedCurvature
