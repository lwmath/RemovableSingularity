/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellTaper
public import RemovableSingularityLean.Weights.BandMomentKernel
import RemovableSingularityLean.IntrinsicFlux.FluxSurfaceColumns
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Radial and angular derivatives of the cutoff

§7. Only the closed representative of the upper stopping
time is differentiated. The original time gives the values on the open angle interval.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius

variable {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

local notation "D" => fderiv ℝ

private theorem band_moment_cell_angle {X : Q → E3} {q : Q} {ν : E3 → E3} {u : E3 → ℝ}
    (hs : embedded_surface S) (hX : DifferentiableAt ℝ X q) (hm : ∀ᶠ z in 𝓝 q, X z ∈ S)
    (hν : ContinuousWithinAt ν S (X q) ∧ ∀ᶠ y in 𝓝[S] (X q), euclideanUnitNormal S y (ν y))
    (hu : DifferentiableWithinAt ℝ u S (X q)) :
    deriv (fun θ => u (X (q.1,θ))) q.2 = ⟪gapBaseGradient S u (X q), D X q (0,1)⟫ := by
  let σ := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have he : σ q.swap = q := rfl
  have hd := (show HasFDerivAt X (D X q) (σ q.swap) by rw [he]; exact hX.hasFDerivAt).comp
    q.swap (σ.toContinuousLinearMap.hasFDerivAt)
  have hn : ∀ᶠ z in 𝓝 q.swap, (X ∘ σ) z ∈ S := by
    exact (σ.continuous.tendsto q.swap).eventually (by rwa [he])
  have ha := (flux_surface_columns (X := X ∘ σ) (q := q.swap) hs hd.differentiableAt hn hν hu).1
  rw [hd.fderiv] at ha
  exact ha

theorem band_moment_cell_columns {X : Q → E3} {q : Q} {ν : E3 → E3} {u : E3 → ℝ}
    (hs : embedded_surface S) (hX : DifferentiableAt ℝ X q) (hm : ∀ᶠ z in 𝓝 q, X z ∈ S)
    (hν : ContinuousWithinAt ν S (X q) ∧ ∀ᶠ y in 𝓝[S] (X q), euclideanUnitNormal S y (ν y))
    (hu : DifferentiableWithinAt ℝ u S (X q))
    {l : ℝ} (hl : 0 < l) {τ B : ℝ → ℝ} (hτ : EqOn τ B Θ)
    (ht : DifferentiableAt ℝ τ q.2) (hθ : q.2 ∈ Ioo (-π) π) (hq : q.1 ∈ Ioo l (B q.2))
    {n : ℕ} (he : ∀ θ ∈ Θ, ∀ t ∈ Ioo 0 (B θ), u (X (t,θ)) = bandMomentTaper l n (B θ) t) :
    let a := bandMomentKernel l n (τ q.2 - q.1)
    let G := gapBaseGradient S u (X q)
    ⟪G,D X q (1,0)⟫ = -a ∧ ⟪G,D X q (0,1)⟫ = a * deriv τ q.2 := by
  intro a G
  let c := ((n:ℝ)+1)/l
  have hθ' : q.2 ∈ Θ := Ioo_subset_Ioc_self hθ
  have he' (t θ : ℝ) (h : θ ∈ Θ) (ht' : t ∈ Ioo l (τ θ)) :
      u (X (t,θ)) = fluxRadiusCut (c * (τ θ - t)) := by
    have hu' : 3/4 ≤ 2*t/l := (le_div_iff₀ hl).mpr (by linarith only [ht'.1,hl])
    rw [hτ h] at ht' ⊢
    rw [he θ h t ⟨hl.trans ht'.1,ht'.2⟩,bandMomentTaper,flux_radius_cut.2.2.2.1 _ hu',one_mul]
  have hq' : q.1 ∈ Ioo l (τ q.2) := by rwa [hτ hθ']
  have hr : (fun t => u (X (t,q.2))) =ᶠ[𝓝 q.1]
      fun t => fluxRadiusCut (c * (τ q.2 - t)) := by
    filter_upwards [Ioo_mem_nhds hq'.1 hq'.2] with t h
    exact he' t _ hθ' h
  have ha : (fun θ => u (X (q.1,θ))) =ᶠ[𝓝 q.2]
      fun θ => fluxRadiusCut (c * (τ θ - q.1)) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2,ht.continuousAt.eventually (Ioi_mem_nhds hq'.2)]
      with θ h h'
    exact he' _ _ (Ioo_subset_Ioc_self h) ⟨hq.1,h'⟩
  have hΦ := flux_radius_cut.1.differentiable (by simp)
  have h₁ := (hΦ _).hasDerivAt.comp q.1
    (((hasDerivAt_id' q.1).const_sub (τ q.2)).const_mul c)
  have h₂ := (hΦ _).hasDerivAt.comp q.2 ((ht.hasDerivAt.sub_const q.1).const_mul c)
  simp only [Function.comp_def] at h₁ h₂
  dsimp only [G,a,bandMomentKernel]
  rw [← (flux_surface_columns hs hX hm hν hu).1,← band_moment_cell_angle hs hX hm hν hu,
    hr.deriv_eq,ha.deriv_eq,h₁.deriv,h₂.deriv]
  unfold c
  constructor <;> ring

end RemovableSingularityLean.Weights
