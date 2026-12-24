/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusReal
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusAE
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.IntrinsicFlux.FluxAdjustedComparable
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Positivity

/-!
# The ordinary integral of the corrected radius error

§5. Choose the cap ceiling and
comparison factor before translation and rescaling. For a
selection with parameters H, d and k the same coefficient
works for every admissible test. The estimate uses mass
stationarity and does not require stability or a global normal.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1
local notation "μ" => surfaceMeasure E3

theorem flux_radius_integral {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ L : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ 0 < L ∧ ∃ N : ℝ → ℝ → ℝ → ℝ,
      (∀ H d k, 0 ≤ N H d k) ∧
    ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    let G := fun y : E3 => F (c + τ • y)
    ∀ {S V W K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ},
      embedded_surface S → proper_in S W → IsOpen W → massStationary G S →
      0 < d → d ≤ ρ → 0 < k → K ⊆ ball (0:E3) (1/4) →
      FluxTurnSelection S V K H d k P A T →
      let s := fluxRadius S P d k
      let r := fluxAdjustedRadius G S P d k
      (∀ x ∈ S ∩ V, 0 < r x ∧ s x / L ≤ r x ∧ r x ≤ s x * L) ∧
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
      let w := fun x => f x ^ 2 * ‖fluxRadiusDefect G S P d k x‖ ^ 2
      (∀ᵐ x ∂(surfaceMeasure E3).restrict S, f x ≠ 0 →
        DifferentiableWithinAt ℝ (fun y => Real.log (r y)) S x) ∧
      IntegrableOn w S μ ∧ IntegrableOn (fluxOrdinaryEnergy S f) S μ ∧
        (∫ x in S, w x ∂μ) ≤ N H d k * (∫ x in S, fluxOrdinaryEnergy S f x ∂μ) := by
  obtain ⟨ρ,B,C,hρ,hρ',_,_,hbound⟩ := flux_radius_error hl hb hh hf hell
  obtain ⟨L,hL,hcomp⟩ := flux_adjusted_comparable hl hb hh hf hell
  let D₀ := fun H d k : ℝ => E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
  let M := fun H d k : ℝ => E (3*C^2) * (1 + D₀ H d k) + E (B^2) * E (2 * (40/(k*d))^2)
  refine ⟨ρ,L,hρ,hρ',hL,fun H d k => (M H d k).toReal,
    fun _ _ _ => ENNReal.toReal_nonneg,?_⟩
  intro c τ hτ G S V W K P H d k A T hs hp ho hstat hd hcap hk hK hsel s r
  refine ⟨hcomp c τ hτ hs hd hk hK hsel,?_⟩
  intro f htest hm w
  obtain ⟨hdiff,hbnd⟩ := hbound c τ hτ hs hp ho hstat hd hcap hk hK hsel htest hm
  obtain ⟨_,hh',hf',hell'⟩ := flux_scale_inputs hb hh hf hell hτ
  have hw := flux_radius_ae hl hh' hf' hell' hs hd hk hK hsel htest hm
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hsel
  obtain ⟨_,_,_,_,_,_,_,hme,hfin,_⟩ := ht htest hm
  have hM : M H d k < ⊤ := by unfold M D₀; finiteness
  exact ⟨hdiff,flux_radius_real hM hme hfin hw (fun _ => by positivity) hbnd⟩
end RemovableSingularityLean.IntrinsicFlux
