/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnPairBound
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnPairIdentity
public import RemovableSingularityLean.IntrinsicFlux.FluxAverageDomination
import Mathlib.Tactic.Linarith

/-!
# Product integrability of the signed forward pairing

§5. The finite inverse-square moment of this test
dominates all normalized times, including the unshifted density.
This proves product integrability before interchanging the integrals.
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


theorem flux_turn_pair_integrable {U K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hp : proper_in S U) (ho : IsOpen U)
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    {f : E3 → ℝ} {N v : E3 → E3}
    (hfield : FluxTurnFields S (fluxOmega S P d k) ν (fluxRadius S P d k) f (FluxShiftRel L g B) N v)
    (hd : 0 < d) (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    {β : E3 × E3 → Cov} {M : ℝ} (hM : 0 ≤ M)
    (hval : ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖β p‖ ≤ M)
    (hl : LocallyLipschitzOn S f) (hβ : Continuous β) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    let Y := fluxShiftPairing F s (fluxTurnPair S f N v β)
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    Integrable (fluxSurfaceTurn S ν β s f) μ ∧
      (∀ u ∈ Ioc (0:ℝ) 1, Integrable (Y u) μ) ∧
      Integrable (fun z : E3 × ℝ => Y z.2 z.1) (μ.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  intro F s Y μ
  have : SigmaFinite μ := flux_shift_sigma hs hp ho d k
  have hb' (x) (hx : x ∈ S) (hne : f x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hf x hx hne)
  have hw : (∫⁻ x, E (8*M) * E ((f x / s x)^2) ∂μ) < ⊤ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hsel
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hint,_⟩ := ht hl hb'
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_mono_set (show fluxOmega S P d k ⊆ S from fun _ h => h.1)).trans_lt hint)
  have hm := flux_turn_pair_measurable hs hl.continuousOn hfield.1 hfield.2.1 hβ
  obtain ⟨hy,hprod,_⟩ := flux_shift_pairing (flux_shift_maps hsel ha hb.1).1
    (flux_shift_radius_measurable hs hsel.1 d k) hm
  have hd' := flux_turn_pair_bound hs hν hsel ha hb hfield hd hf hM hval
  have hi : ∀ᵐ x ∂μ, E |Y 0 x| ≤ E (8*M) * E ((f x / s x)^2) ∧
      ∀ u ∈ Ioc (0:ℝ) 1, E |Y u x| ≤ E (8*M) * E ((f x / s x)^2) := by
    filter_upwards [ae_restrict_mem (measurableSet_fluxOmega hs hsel.1 (d := d) (k := k))]
      with x hx
    exact ⟨hd' x hx.1 0 ⟨le_rfl,zero_le_one⟩,fun u hu => hd' x hx.1 u (Ioc_subset_Icc_self hu)⟩
  obtain ⟨h₀,hrest⟩ := flux_average_domination (Y := Y) (hy 0) hprod hy hw hi
  exact ⟨h₀.congr (flux_turn_pair_identity hs hsel ha hb hfield β).1,hrest⟩

end RemovableSingularityLean.IntrinsicFlux
