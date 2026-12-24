/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSideDisk
public import RemovableSingularityLean.LocalGeometry.ChartScaleBounds
import Mathlib.Tactic.Linarith

/-!
# One-sided estimates over a compact subchart

§2 and §4 and §6. The physical center and
the scale come after the disk radius, curvature bound and all
convergence thresholds. The surface and the reference disk here
are in the rescaled coordinates.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem tube_side_disk_scaled (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    (L : ℝ)
    {b r A Δ : ℝ} (hb₀ : 0 < b) (hr : 0 < r) (hA : 0 < A) (hΔ : 0 < Δ) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ d ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∃ δ : Ioo (0:ℝ) 1 → Ioo (0:ℝ) 1 → Ioi (0:ℝ) → Ioi (0:ℝ),
    ∀ (c : E3) (ρ : ℝ), ρ ∈ Icc (0 : ℝ) 1 → (∀ y ∈ B, c + ρ • y ∈ k) →
    let F := fun y n => chartScale (chartIntegrand φ G) c ρ (y, n)
    ∀ {s : ℝ} {i : Plane →ₗᵢ[ℝ] E3} {p q : Plane} {e : E3} {u : Plane → ℝ},
    dist q p + r + Δ ≤ s → ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
    (∀ z ∈ ball p s, ContDiffAt ℝ 2 u z) →
    (∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ 1) →
    (∀ z ∈ ball p s, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ L) →
    let P := i.toContinuousLinearMap.adjoint
    let h := fun x => ⟪e,x⟫ - u (P x)
    let S₀ := (fun z => i z + u z • e) '' ball p s
    let U := {x : E3 | P x ∈ ball p s ∧ |h x| < A}
    let V := U ∩ {y | 0 < h y}
    U ⊆ ball 0 (1/4) → stationary F S₀ U →
    ∀ {S : Set E3} {τ : ℝ},
      embedded_surface S → proper_in S V → stationary F S V → stable F S V →
      (∀ R ∈ Ioo (0 : ℝ) s, ∀ x ∈ closure S, P x ∈ closedBall p R → h x ≠ 0) →
      τ ∈ Ioc (0 : ℝ) t → μ S ≤ E (τ ^ (-b)) →
      ∀ x ∈ S, P x ∈ closedBall q r → h x ≤ τ →
      let a := i (P x)
      ∃ v v₀ : Plane → ℝ,
        let g := fun y => a + d • (i y + v y • e)
        tubeWallUnit S a e d i v ∧ tubeWallUnit S₀ a e d i v₀ ∧ g 0 = x ∧
        (∀ y ∈ ball 0 1, d * (v y - v₀ y) = h (g y) ∧ h (g y) ∈ Ioc (0 : ℝ) (C * τ)) ∧
        (∀ y ∈ ball 0 (1 / 2), gapBaseCurvature S (g y) ≤ C) ∧
        ∀ (s γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)),
          τ ≤ (δ s γ ε).val → tubeWallSmall (v - v₀) s.val γ.val ε.val := by
  obtain ⟨l,hl,_,_,hscale⟩ := chartScale_uniform he hs hG hk hsub zero_lt_one
  have hΛ := inv_pos.mpr hl
  have hL : 0 < max L l⁻¹ := hΛ.trans_le (le_max_right _ _)
  obtain ⟨t,ht,d,hd,C,hC,δ,hwall⟩ :=
    tube_side_disk_uniform hN hW hΛ hl hL hb₀ hr hA hΔ
  refine ⟨t,ht,d,hd,C,hC,δ,?_⟩
  intro c ρ hρ hc F
  have h (y) (hy : y ∈ B) := hscale c ρ hρ y (hc y hy)
  have hu (x) (hx : x ∈ B) (n : E3) (hn : ‖n‖ = 1) :=
    (h x hx).2.2 n hn
  have hder (x) (hx : x ∈ B) (n : E3) (hn : ‖n‖ = 1) :
      ‖fderiv ℝ (Function.uncurry F) (x,n)‖ ≤ max L l⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ max L l⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ max L l⁻¹ := by
    have H := (hu x hx n hn).2.1
    change 2 * ‖iteratedFDeriv ℝ 1 (Function.uncurry F) (x,n)‖ +
      3 * ‖iteratedFDeriv ℝ 2 (Function.uncurry F) (x,n)‖ +
      4 * ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ l⁻¹ at H
    rw [norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one] at H
    have h₁ := norm_nonneg (fderiv ℝ (Function.uncurry F) (x,n))
    have h₂ := norm_nonneg (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n))
    have h₃ := norm_nonneg (iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n))
    constructor
    · exact le_max_of_le_right (by linarith only [H,h₁,h₂,h₃])
    constructor <;> exact le_max_of_le_right (by linarith only [H,h₁,h₂,h₃])
  intro s i p q e u hrs hn hi hw hd' hm
  exact hwall (F := F) (fun y hy n hn => (hu y hy n hn).1)
    (fun y hy => (h y hy).2.1) (fun y hy => (h y hy).1)
    (fun y hy n hn => (hu y hy n hn).2.2) hder hrs hn hi hw hd'
    (fun z hz => (hm z hz).trans (le_max_left _ _))

end RemovableSingularityLean.OneSidedCurvature
