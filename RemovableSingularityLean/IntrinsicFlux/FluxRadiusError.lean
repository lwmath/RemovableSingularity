/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCoreRadius
import RemovableSingularityLean.IntrinsicFlux.FluxCoreIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxOuterRadiusError
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Positivity

/-!
# The squared logarithmic radius error on the entire surface

§5. Use the same cutoff radius on the
exterior and the closed cores. The radial vector is present only on
the exterior. The relative gradient agrees with the branch gradient
where the test is nonzero, except on a surface null set.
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

/-- The error vector in the radius estimate, with the radial term restricted to Ω. -/
@[expose] noncomputable def fluxRadiusDefect (F : E3 → E3 → ℝ) (S P : Set E3)
    (d k : ℝ) (x : E3) : E3 :=
  let s := fluxRadius S P d k
  let e := fluxDirection S s
  let Y := fun y => Real.log (fluxAdjustedRadius F S P d k y)
  fluxIntrinsicTensor F S x (gapBaseGradient S Y x) -
    (fluxOmega S P d k).indicator (fun z => (fluxRadialA F S z (e z) / s z) • e z) x

theorem flux_radius_error {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ B C : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ 0 < B ∧ 0 < C ∧
    ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    let G := fun y : E3 => F (c + τ • y)
    ∀ {S V W K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ},
      embedded_surface S → proper_in S W → IsOpen W → massStationary G S →
      0 < d → d ≤ ρ → 0 < k → K ⊆ ball (0:E3) (1/4) →
      FluxTurnSelection S V K H d k P A T →
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
      let Y := fun y => Real.log (fluxAdjustedRadius G S P d k y)
      let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
      let W₀ := ∫⁻ y in S, fluxEnergy S f y ∂μ
      (∀ᵐ x ∂(surfaceMeasure E3).restrict S, f x ≠ 0 → DifferentiableWithinAt ℝ Y S x) ∧
        (∫⁻ x in S, E (f x ^ 2 * ‖fluxRadiusDefect G S P d k x‖ ^ 2) ∂μ) ≤
          (E (3*C^2) * (1 + D₀) + E (B^2) * E (2 * (40/(k*d))^2)) * W₀ := by
  obtain ⟨ρ,B,hρ,hρ',hB,hcore⟩ := flux_core_radius hl hb hh hf hell
  obtain ⟨C,hC,houter⟩ := flux_outer_radius_error hl hb hh hf hell
  refine ⟨ρ,B,C,hρ,hρ',hB,hC,?_⟩
  intro c τ hτ G S V W K P H d k A T hs hp ho hstat hd hcap hk hK hsel f htest hm Y D₀ W₀
  let Ω := fluxOmega S P d k
  let R := fluxRadiusDefect G S P d k
  have hΩ : MeasurableSet Ω := measurableSet_fluxOmega hs hsel.1
  have hc (x) (hx : x ∈ S) (hn : x ∉ Ω) (hxp : x ∉ P) (hfx : f x ≠ 0) :=
    hcore c τ hτ hs hp ho hstat hd hcap hk hK hsel hx (hm x hx hfx) hn hxp
  obtain ⟨hnull,hbnd⟩ := flux_core_integral (C := B) (R := R) (f := f) hs hsel (by
    intro x hx hn hxp hfx
    obtain ⟨hpos,_,h⟩ := hc x hx hn hxp hfx
    refine ⟨hpos,?_⟩
    dsimp only [R,fluxRadiusDefect]
    rw [indicator_of_notMem hn,sub_zero]
    exact h)
  obtain ⟨ha,he⟩ := houter c τ hτ hs hd hk hK hsel htest hm
  have hu : S ⊆ Ω ∪ S \ Ω := fun x hx => or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩
  constructor
  · apply ae_restrict_of_ae_restrict_of_subset hu
    rw [ae_restrict_union_iff]
    constructor
    · filter_upwards [ae_restrict_mem hΩ,ha] with x hx h hn
      exact (h hn).congr_of_eventuallyEq_of_mem
        (flux_adjusted_exterior hs hd hk hsel hx G).1 hx.1
    filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).diff hΩ),hnull] with x hx h hn
    exact (hc x hx.1 hx.2 h hn).2.1
  rw [add_mul]
  refine (lintegral_mono_set hu).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ hbnd))
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) he
  filter_upwards [ae_restrict_mem hΩ] with x hx
  have heq := (flux_adjusted_exterior hs hd hk hsel hx G).2
  dsimp only [fluxRadiusDefect]
  rw [indicator_of_mem hx,heq]
end RemovableSingularityLean.IntrinsicFlux
