/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnPairError
public import RemovableSingularityLean.IntrinsicFlux.FluxPairingChange

/-!
# Signed error at a fixed time in one turn

§5. Transfer the signed forward pairing before
taking the absolute value. The resulting bound is independent
of the normalized time.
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

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}


theorem flux_turn_pair_deviation {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {β : E3 × E3 → Cov} {L₀ : ℝ} (hL : 0 ≤ L₀) (hβ : ContDiff ℝ ∞ β)
    (hD : ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖D β p‖ ≤ L₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hval : ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖β p‖ ≤ M)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    (hd : 0 < d) {f : E3 → ℝ} (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r)
    {N v : E3 → E3}
    (hfield : FluxTurnFields S (fluxOmega S P d k) ν (fluxRadius S P d k) f (FluxShiftRel L g B) N v)
    (hl : LocallyLipschitzOn S f) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    let F := FluxShiftRel L g B
    let G := fun t x y => F t y x
    let s := fluxRadius S P d k
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    let Φ := fluxTurnPair S f N v β
    let Y := fluxShiftPairing F s Φ u
    Integrable (fluxSurfaceTurn S ν β s f) μ → Integrable Y μ →
      E |(∫ y, fluxSurfaceTurn S ν β s f y ∂μ) - ∫ x, Y x ∂μ| ≤
        ∫⁻ y, fluxBackwardError G S s f M L₀ y ∂μ := by
  intro F G s μ Φ Y hi hY
  have hm := flux_turn_pair_measurable hs hl.continuousOn hfield.1 hfield.2.1 hβ.continuous
  have hbuf (x) (hx : x ∈ S) (y) (hne : Φ x y ≠ 0) : closedBall x (2*π*s x + 13/4*d) ⊆ V :=
    flux_shift_margin_one hd hsel hf x (subset_closure ⟨hx,fun hz =>
      hne (by simp [Φ,fluxTurnPair,hx,hz])⟩) hx
  obtain ⟨hZ,he⟩ := flux_pairing_change hs hsel ha hb.1 hm hu hbuf hY
  rw [he,← integral_sub hi hZ,← Real.norm_eq_abs,ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [flux_turn_pair_error hs hd' hK hν hsel ha hL hβ hD hM hval hb hd hf hbound
    hfield hu] with y hy
  simpa only [Pi.sub_apply,← ofReal_norm,Real.norm_eq_abs] using hy

end RemovableSingularityLean.IntrinsicFlux
