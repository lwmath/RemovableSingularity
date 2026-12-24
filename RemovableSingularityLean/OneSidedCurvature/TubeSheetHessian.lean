/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSheetPair
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedAgreement
public import RemovableSingularityLean.OneSidedCurvature.NHNormalSobolev

/-!
# Second derivatives of the normal lift used in the band

§2 and §6. On the open half disk use uniqueness of
the original lift. No boundary values of its ambient extension are
needed to identify the distributional derivatives.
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

local notation "D" => ball (0:Plane) (1 / 2)

theorem tube_sheet_hessian (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {p γ : ℝ} (hp : 1 < p) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ {T Ω : Set E3}, embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {c e : E3} {i : Plane →ₗᵢ[ℝ] E3} {a : ℝ} {u v : Plane → ℝ},
    0 < a → 2 * a ≤ 1 → closedBall c (2 * a) ⊆ Ω ∩ k →
    ‖e‖ = 1 → (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) →
    tubeWallUnit T c e a i u → tubeWallUnit T c e a i v →
    u 0 = 0 → v 0 ≤ δ →
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4)) →
    fderiv ℝ u 0 = 0 →
    ∀ H : Plane → ℝ, H 0 = v 0 →
    (∀ x ∈ D,
      let s := H x / ‖e - i (gradient u x)‖
      x - s • gradient u x ∈ ball 0 1 ∧ v (x - s • gradient u x) = u x + s) →
    ∃ Z : Fin 2 → Fin 2 → Plane → ℝ, ∀ k j,
      let b := EuclideanSpace.basisFun (Fin 2) ℝ
      let μ := volume.restrict D
      MemLp (Z k j) (ENNReal.ofReal p) μ ∧ lpNorm (Z k j) (ENNReal.ofReal p) μ ≤ C * H 0 ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
        (∫ x in D, ψ x * Z k j x) =
          -(∫ x in D, fderiv ℝ ψ x (b j) * fderiv ℝ H x (b k)) := by
  obtain ⟨l,hl,hpair⟩ := tube_sheet_pair he hs hG hk hsub
  obtain ⟨C,δ,hC,hδ,_,_,h⟩ := nh_normal_sobolev hl (inv_pos.mpr hl)
    (by norm_num : (0:ℝ) < 1 / 2) (by norm_num : (1:ℝ) / 2 < 3 / 4) (by norm_num)
    hp hγ.1 hγ.2
  refine ⟨C,min (1 / 16) δ,hC,lt_min (by norm_num) hδ,?_⟩
  intro T Ω hT hpr hstat hstable c e i a u v ha ha' hball hn hi hu hv hu0 hv0 hb hd0 H h0 hH
  obtain ⟨hv₁,hv₂⟩ := le_min_iff.mp hv0
  obtain ⟨hh,hf,hd,hell,h₁,h₂,hlt⟩ :=
    hpair hT hpr hstat hstable ha ha' hball hn hi hu hv hu0 hv₁ hb
  have hv' : 0 < v 0 := by
    simpa only [hu0] using hlt 0 (mem_ball_self zero_lt_one)
  have hc := h _ hh hf hd hell 0 e (1 / 2) i u v (by norm_num) (by norm_num) hn
    (fun z => (hi _).mpr ⟨z,rfl⟩) h₁ h₂ (Or.inl hlt) (v 0)
    (by simp [hd0,graphNormalHorizontal])
    (by simp [hd0,hu0,graphNormalHorizontal,graphNormalVertical]) (by rwa [abs_of_pos hv'])
  rw [abs_of_pos hv',← h0] at hc
  obtain ⟨_,t,_,hcross,_,_,_,_,_,_,_,_,_,Z,hZ⟩ := hc
  obtain ⟨_,hder⟩ := tube_fixed_agreement (H := H) (t := t) hn hi hv hb hH
    (fun x hx => ⟨ball_subset_ball (by norm_num) (hcross x hx).2.1,(hcross x hx).2.2.1⟩)
  refine ⟨Z,?_⟩
  intro k j b μ
  obtain ⟨⟨_,hm,hw⟩,_,hlp,_⟩ := hZ k j
  refine ⟨hm,hlp,?_⟩
  intro ψ hψ hcomp hsupp
  rw [hw ψ hψ hcomp hsupp]
  apply congrArg Neg.neg
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  rw [hder hx]

end RemovableSingularityLean.OneSidedCurvature
