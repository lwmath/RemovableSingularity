/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxScaleSmooth
public import RemovableSingularityLean.IntrinsicFlux.FluxScaledDerivative
public import RemovableSingularityLean.IntrinsicFlux.FluxSmoothEstimate

/-!
# Uniform approximation along rescaled geodesics

§5. Choose the smooth covectors once in
the original coordinates, with their derivative bound fixed before
the patch. The unapproximated error is linear in the scale.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1
local notation "T" => (Set.prod K (sphere (0 : E3) 1))

theorem flux_scaled_estimate {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ σ : ℝ, 0 < σ →
    ∃ B₀ : Data → Cov, ∃ β₀ : E3 × E3 → Cov, ∃ D : ℝ, 0 < D ∧
      ∀ (c : E3) (r : ℝ), ‖c‖ + |r| / 2 ≤ 1 / 2 →
      let G := fun y : E3 => F (c + r • y)
      let B := B₀ ∘ fluxScaleFrame c r
      let β := β₀ ∘ fluxScalePoint c r
      ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ β ∧
      (∀ p ∈ fluxFrames, B p p.1.2 = 0 ∧ ‖B p‖ ≤ π * M ∧
        ‖fluxAngularD B p‖ ≤ 2*M ∧ ‖fderiv ℝ B p‖ ≤ D) ∧
      (∀ p ∈ T, β p p.2 = 0 ∧ ‖β p‖ ≤ M ∧ ‖fderiv ℝ β p‖ ≤ D) ∧
      ∀ {S : Set E3} {γ V : ℝ → E3} {t : ℝ} {g : E3 → ℝ},
      embedded_surface S → massStationary G S → γ t ∈ K →
      defines_surface_at 2 g S (γ t) → MassUnitAt S γ V t → (∀ᶠ r in 𝓝 t, γ r ∈ S) →
      let x := γ t
      let N := gapLocalNormal g
      let n := N x
      let e := fluxOrientedFrame n (V t)
      let a := fun r => fluxRadialA G S (γ r) (V r)
      DifferentiableAt ℝ a t ∧
        |deriv a t - (fluxAngularD B ((x,n),e) (fderiv ℝ N x (e 0)) +
          β (x,n) (fderiv ℝ N x (e 1)))| ≤ |r| * C + σ * gapBaseCurvature S x := by
  obtain ⟨C,hC,herr⟩ := flux_radial_error_bound hl hf hell
  obtain ⟨M,hM,happ⟩ := flux_approximation hl hh hf hell
  refine ⟨C,M,hC,hM,?_⟩
  intro σ hσ
  obtain ⟨B₀,β₀,D,hD,hB,hβ,ha,hb',hL⟩ := happ σ hσ
  refine ⟨B₀,β₀,D,hD,?_⟩
  intro c r h G B β
  obtain ⟨hr,hK,_⟩ := flux_scale_patch h
  obtain ⟨hB',hβ',h₁,h₂⟩ := flux_scale_smooth hB hβ c hr
  refine ⟨hB',hβ',?_,?_,?_⟩
  · intro p hp
    have hm : fluxScaleFrame c r p ∈ fluxFrames :=
      ⟨⟨⟨⟨hK hp.1.1.1.1,hp.1.1.1.2⟩,hp.1.1.2⟩,hp.1.2⟩,hp.2⟩
    obtain ⟨ht,hs,hd,hd',_⟩ := ha _ hm
    exact ⟨ht,hs,by rw [show fluxAngularD B p = _ from (h₁ p).1]; exact hd,
      (h₁ p).2.trans hd'⟩
  · intro p hp
    have hm : fluxScalePoint c r p ∈ T := ⟨hK hp.1,hp.2⟩
    obtain ⟨ht,hs,hd,_⟩ := hb' _ hm
    exact ⟨ht,hs,(h₂ p).trans hd⟩
  intro S γ V t g hs hstat hx hg hu hm x N n e a
  let y := c + r • x
  have hy : y ∈ K := hK hx
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have ho := (flux_unit_normal hs hg hu hm).1
  obtain ⟨he,ht⟩ := flux_oriented_frame hn hu.2.1 ho
  have hk (i) := flux_normal_bound hs hu.1 hg (ht i) (he.1 i)
  have hd := flux_scaled_derivative hl hb hh hf hell h hs hstat hx hg hu hm
  have hd' : |deriv a t - (fluxLFrame F ((y,n),e) (fderiv ℝ N x (e 0)) +
      fluxBetaSphere F (y,n) (fderiv ℝ N x (e 1)))| ≤ |r| * C := by
    unfold a
    rw [hd.deriv,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_left (herr _ (flux_frames_mem hy hn he ht)) (abs_nonneg _)
  have hl' : fluxAngularD B ((x,n),e) = fluxAngularD B₀ ((y,n),e) := (h₁ _).1
  rw [hl']
  exact ⟨hd.differentiableAt,flux_pair_error hσ hd' (hL y hy n (V t) hn hu.2.1 ho)
    (hb' (y,n) ⟨hy,mem_sphere_zero_iff_norm.mpr hn⟩).2.2.2 (hk 0) (hk 1)⟩


end RemovableSingularityLean.IntrinsicFlux
