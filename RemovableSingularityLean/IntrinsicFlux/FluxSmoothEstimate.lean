/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFormJump
public import RemovableSingularityLean.IntrinsicFlux.FluxAmbientEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The radial estimate with smooth covectors

§5. Evaluate the angular approximation on the true
normal derivative in the radial direction and the transverse
approximation on the other column. Their combined error is at most
σ times the geometric curvature.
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

theorem flux_pair_error {L R : E3 →ₗ[ℝ] ℝ} {a b : Cov} {u v : E3}
    {d C σ k : ℝ} (hσ : 0 < σ) (hd : |d - (L u + R v)| ≤ C)
    (ha : ‖a - L.toContinuousLinearMap‖ ≤ 2*(σ/3))
    (hb : ‖b - R.toContinuousLinearMap‖ ≤ σ/3) (hu : ‖u‖ ≤ k) (hv : ‖v‖ ≤ k) :
    |d - (a u + b v)| ≤ C + σ*k := by
  have ha' : |a u - L u| ≤ 2*(σ/3)*k := by
    rw [← Real.norm_eq_abs]
    exact ((a - L.toContinuousLinearMap).le_of_opNorm_le ha u).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
  have hb' : |b v - R v| ≤ σ/3*k := by
    rw [← Real.norm_eq_abs]
    exact ((b - R.toContinuousLinearMap).le_of_opNorm_le hb v).trans
      (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [abs_le] at hd ha' hb' ⊢
  constructor <;> linarith only [hd, ha', hb']

theorem flux_smooth_estimate {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ σ : ℝ, 0 < σ →
    ∃ B : Data → Cov, ∃ β : E3 × E3 → Cov, ∃ D : ℝ, 0 < D ∧
      ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ β ∧
      (∀ p ∈ fluxFrames, B p p.1.2 = 0 ∧ ‖B p‖ ≤ π * M ∧
        ‖fluxAngularD B p‖ ≤ 2*M ∧ ‖fderiv ℝ B p‖ ≤ D) ∧
      (∀ p ∈ T, β p p.2 = 0 ∧ ‖β p‖ ≤ M ∧ ‖fderiv ℝ β p‖ ≤ D) ∧
      ∀ {S : Set E3} {γ V : ℝ → E3} {t : ℝ} {g : E3 → ℝ},
      embedded_surface S → massStationary F S → γ t ∈ K →
      defines_surface_at 2 g S (γ t) → MassUnitAt S γ V t → (∀ᶠ r in 𝓝 t, γ r ∈ S) →
      let x := γ t
      let N := gapLocalNormal g
      let n := N x
      let e := fluxOrientedFrame n (V t)
      let a := fun r => fluxRadialA F S (γ r) (V r)
      DifferentiableAt ℝ a t ∧
        |deriv a t - (fluxAngularD B ((x,n),e) (fderiv ℝ N x (e 0)) +
          β (x,n) (fderiv ℝ N x (e 1)))| ≤ C + σ * gapBaseCurvature S x := by
  obtain ⟨C,hC,hest⟩ := flux_ambient_estimate hl hb hh hf hell
  obtain ⟨M,hM,happ⟩ := flux_approximation hl hh hf hell
  refine ⟨C,M,hC,hM,?_⟩
  intro σ hσ
  obtain ⟨B,β,D,hD,hB,hβ,ha,hb',hL⟩ := happ σ hσ
  refine ⟨B,β,D,hD,hB,hβ,?_,?_,?_⟩
  · intro p hp
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := ha p hp
    exact ⟨h₁,h₂,h₃,h₄⟩
  · intro p hp
    obtain ⟨h₁,h₂,h₃,_⟩ := hb' p hp
    exact ⟨h₁,h₂,h₃⟩
  intro S γ V t g hs hstat hx hg hu hm x N n e a
  obtain ⟨hd,herr⟩ := hest hs hstat hx hg hu hm
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have ho := (flux_unit_normal hs hg hu hm).1
  obtain ⟨he,ht⟩ := flux_oriented_frame hn hu.2.1 ho
  have hK (i) := flux_normal_bound hs hu.1 hg (ht i) (he.1 i)
  exact ⟨hd,flux_pair_error hσ herr (hL x hx n (V t) hn hu.2.1 ho)
    (hb' (x,n) ⟨hx,mem_sphere_zero_iff_norm.mpr hn⟩).2.2.2 (hK 0) (hK 1)⟩

end RemovableSingularityLean.IntrinsicFlux
