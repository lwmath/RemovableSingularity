/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedSmall
public import RemovableSingularityLean.OneSidedCurvature.TubeFrameDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparison and small slope for the same normal height

§2 and §6. Convert the vertical comparison to one
relative to central normal height. Keep the two separate estimates
for the height and its derivative in the same graph units.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open NormedSpace Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "D" => ball (0:Plane) (1 / 2)

@[expose] def tubeFixedHeight (T : Set E3) (c e : E3) (a t C K ε : ℝ) : Prop :=
  ∃ (i : Plane →ₗᵢ[ℝ] E3) (u v H : Plane → ℝ),
    let g := fun x => c + a • (i x + u x • e)
    let n := fun x => normalize (e - i (gradient u x))
    ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) ∧
    tubeWallUnit T c e a i u ∧ tubeWallUnit T c e a i v ∧
    u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧ v 0 = t / a ∧
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4)) ∧
    tubeWallBounds u (4 / 5) (1 / 2) K ∧ tubeWallSmall (v - u) (3 / 4) (1 / 2) ε ∧
    g 0 = c ∧ H 0 = t / a ∧ g 0 + (a * H 0) • n 0 = c + t • e ∧
    (∀ p : E3, intrinsicEDist T c p < ENNReal.ofReal (a / 2) → ∃ z ∈ D, g z = p) ∧
    (∀ x ∈ D, ContDiffAt ℝ 1 H x ∧ 0 < H x ∧
      H x ≤ ε ∧ ‖fderiv ℝ H x‖ ≤ ε ∧
      H x ≤ C * H 0 ∧ H 0 ≤ C * H x ∧
      H x ∈ Icc ((v x - u x) / 2) (6 * (v x - u x)) ∧
      (n x = gapBaseNormal T (g x) (g x) ∨ n x = -gapBaseNormal T (g x) (g x)) ∧
      g x + (a * H x) • n x ∈ T)

theorem tube_fixed_height (hN : planarFluxHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {T Ω : Set E3}, embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {c e : E3} {a t : ℝ}, 0 < a → 2 * a ≤ 1 → closedBall c (2 * a) ⊆ Ω ∩ k →
    t / a ≤ δ → tubeFixedDisk T c e a t → tubeFixedHeight T c e a t C K ε := by
  obtain ⟨C,hC,hsmall⟩ := tube_fixed_small hN he hs hG hk hsub
  obtain ⟨K,hK,hbounds⟩ := tube_fixed_bounds he hs hG hk hsub
    (by constructor <;> norm_num : (1 / 2:ℝ) ∈ Ioo (0:ℝ) 1)
  refine ⟨6 * C,K,by linarith only [hC],hK,?_⟩
  intro ε hε
  let η := min (1 / 4) (ε / 786)
  have hη : η ∈ Ioc (0:ℝ) (1 / 4) := ⟨lt_min (by norm_num) (by positivity),min_le_left _ _⟩
  have hη' : η ≤ ε / 786 := min_le_right _ _
  obtain ⟨δ,hδ,h⟩ := hsmall (by constructor <;> norm_num : (1 / 2:ℝ) ∈ Ioo (0:ℝ) 1) hη.1
  refine ⟨δ,hδ,?_⟩
  intro T Ω hT hp hstat hstable c e a t ha ha' hball ht hpair
  obtain ⟨i,u,v,H,hn,hi,hu,hv,hu0,hd0,hv0,hgap,hg,hH0,hy,hcore,hH,hder⟩ := hpair
  obtain ⟨hcomp,hjet⟩ := h hT hp hstat hstable ha ha' hball hn hi hu hv hu0
    (hv0.le.trans ht) hgap
  have hb := hbounds hT hp hstat hstable ha ha' hball hn hi hu (by simp [hu0])
    (fun z hz => (hgap z hz).1.trans (by norm_num))
  have hl : η ≤ ε := by linarith only [hη',hε]
  have hjet' : tubeWallSmall (v - u) (3 / 4) (1 / 2) ε := by
    refine ⟨fun x hx => ⟨(hjet.1 x hx).1.trans hl,(hjet.1 x hx).2.1.trans hl,
      (hjet.1 x hx).2.2.trans hl⟩,?_⟩
    intro x hx y hy
    exact (hjet.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hl (by positivity))
  refine ⟨i,u,v,H,hn,hi,hu,hv,hu0,hd0,hv0,hgap,hb,hjet',hg,hH0,hy,hcore,?_⟩
  intro x hx
  obtain ⟨hc,hpos,hb',hdir,hmem⟩ := hH x hx
  obtain ⟨h₁,h₂⟩ := hcomp x (ball_subset_ball (by norm_num) hx)
  rw [hv0,← hH0] at h₁ h₂
  have h₃ : |v x - u x| ≤ η := (hjet.1 x (ball_subset_ball (by norm_num) hx)).1
  refine ⟨hc,hpos,?_,?_,?_,?_,hb',hdir,hmem⟩
  · linarith only [hb'.2,(abs_le.mp h₃).2,hη',hε]
  · exact (hder hη hjet x hx).trans (by linarith only [hη'])
  · linarith only [hb'.2,h₁]
  · have H' := mul_le_mul_of_nonneg_left hb'.1 (zero_le_one.trans hC)
    linarith only [h₂,H',mul_pos (zero_lt_one.trans_le hC) hpos]

end RemovableSingularityLean.OneSidedCurvature
