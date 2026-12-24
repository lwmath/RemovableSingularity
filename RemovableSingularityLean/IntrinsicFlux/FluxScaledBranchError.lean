/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxScaledLogError
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnIntegral
import RemovableSingularityLean.IntrinsicFlux.FluxBranchFrame
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniform logarithmic radius error along the selected rays

§5. Before applying the core cutoff,
the formula extends to every positive time strictly before the stop.
The normal, frame, divergence and local smooth branch all come from
the given surface and its selection.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1

/-- The corrected radius prior to the cutoff on the cores. -/
@[expose] noncomputable def fluxOuterRadius (F : E3 → E3 → ℝ) (S : Set E3)
    (s : E3 → ℝ) (y : E3) : ℝ :=
  s y * Real.exp (fluxIntrinsicRatio F S y (fluxDirection S s y))

theorem flux_scaled_branch_error {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    let G := fun y : E3 => F (c + τ • y)
    ∀ {S : Set E3} {s u : E3 → ℝ} {γ Y : ℝ → E3} {t : ℝ},
      embedded_surface S → γ t ∈ closedBall (0:E3) (1/2) →
      MassUnitAt S γ Y t → (∀ᶠ r in 𝓝 t, γ r ∈ S) → 0 < s (γ t) →
      ContDiffAt ℝ 2 u (γ t) →
      (∀ᶠ y in 𝓝[S] (γ t), s y = u y ∧ fluxDirection S s y = gapBaseGradient S u y ∧
        ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1) →
      (∀ᶠ r in 𝓝 t, gapBaseGradient S u (γ r) = Y r) →
      let x := γ t
      let e := fluxDirection S s x
      let Z := fun y => Real.log (fluxOuterRadius G S s y)
      DifferentiableWithinAt ℝ Z S x ∧
        ‖fluxIntrinsicTensor G S x (gapBaseGradient S Z x) -
          (fluxRadialA G S x e / s x) • e‖ ≤
          C * (1 + gapBaseCurvature S x + |fluxError S s x|) := by
  obtain ⟨C,hC,h⟩ := flux_scaled_log_error hl hb hh hf hell
  refine ⟨C,hC,?_⟩
  intro c τ hτ G S s u γ Y t hs hx' hunit hm hpos hu ha hr x e Z
  have hx : x ∈ S := hunit.1
  obtain ⟨g,hg⟩ := hs x hx
  obtain ⟨E,hγ,hD,hdiv,he,htan,hE,hv⟩ := flux_branch_frame hs hg hunit hm hr ha
  have hux : s x = u x := (ha.self_of_nhdsWithin hx).1
  have hu₀ : 0 < u x := hpos.trans_eq hux
  have hZ : ∀ᶠ y in 𝓝[S] x, Z y = Real.log (u y) + fluxIntrinsicRatio G S y (E 0 y) := by
    filter_upwards [ha,hv,(hu.continuousAt.eventually (lt_mem_nhds hu₀)).filter_mono
      nhdsWithin_le_nhds] with y hy hy' hy₀
    change 0 < u y at hy₀
    unfold Z fluxOuterRadius
    rw [hy.2.1,hy',hy.1,Real.log_mul hy₀.ne' (Real.exp_pos _).ne',Real.log_exp]
  have hvx : E 0 x = e := (hv.self_of_nhdsWithin hx).trans (ha.self_of_nhdsWithin hx).2.1.symm
  have hest := h c τ hτ (E := E) (Z := Z) hs hx' hg hunit hm hγ hD hdiv he htan hE
    (hu.differentiableAt (by decide)) hu₀ (hv.self_of_nhdsWithin hx).symm hZ
  change DifferentiableWithinAt ℝ Z S x ∧
    ‖fluxIntrinsicTensor G S x (gapBaseGradient S Z x) -
      (fluxRadialA G S x (E 0 x) / u x) • E 0 x‖ ≤
        C * (1 + gapBaseCurvature S x + |fluxDiv S (fluxDirection S s) x - 1/u x|) at hest
  rw [hvx,← hux] at hest
  exact hest
end RemovableSingularityLean.IntrinsicFlux
