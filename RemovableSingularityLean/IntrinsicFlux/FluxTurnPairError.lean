/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnPairBound
public import RemovableSingularityLean.IntrinsicFlux.FluxBackwardError
import Mathlib.Tactic.Positivity

/-!
# The backward pairing at each normalized time

§5. Outside the backward domain the unshifted
test vanishes almost everywhere. On the domain, both terms use
the same normal velocity at the destination.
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


theorem flux_turn_pair_error {K : Set E3} {H : ℝ} (hs : embedded_surface S)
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
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    let G := fun t x y => FluxShiftRel L g B t y x
    let s := fluxRadius S P d k
    let Z := fluxShiftPairing G s (fun y x => fluxTurnPair S f N v β x y) u
    ∀ᵐ y ∂(surfaceMeasure E3).restrict (fluxOmega S P d k),
      E |fluxSurfaceTurn S ν β s f y - Z y| ≤ fluxBackwardError G S s f M L₀ y := by
  intro G s Z
  let J := closure {y ∈ S | f y ≠ 0}
  let w := J.indicator (fun _ => (1 : ℝ≥0∞))
  let t := fun r : ℝ => u*(2*π*r)
  have ht (r) (hr : 0 ≤ r) : 0 ≤ t r := mul_nonneg hu.1.le (by positivity)
  have ht' (y) : t (s y) ≤ 2*π*s y :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hu.2
  have hw : Measurable w := measurable_const.indicator isClosed_closure.measurableSet
  have hh (x) (hx : x ∈ S) (hx' : w x ≠ 0) : closedBall x (t (s x) + 13/4*d) ⊆ V := by
    refine (closedBall_subset_closedBall (add_le_add_left (ht' x) _)).trans
      (flux_shift_margin_one hd hsel hf x ?_ hx)
    by_contra hn
    exact hx' (indicator_of_notMem hn _)
  have hc := flux_shift_on_support hs hsel ha hb (t := t)
    (measurable_const.mul (measurable_const.mul measurable_id)) ht hw.aemeasurable hh
  filter_upwards [hc,ae_restrict_mem (measurableSet_fluxOmega hs hsel.1 (d := d) (k := k))]
    with y hy hΩ
  by_cases hdom : (t (s y),y) ∈ fluxShiftDomain G
  case neg =>
    have hz : f y = 0 := by
      by_contra hn
      have hJ : y ∈ J := subset_closure ⟨hΩ.1,hn⟩
      exact hdom (hy (by rw [show w y = 1 from indicator_of_mem hJ _]; exact one_ne_zero)).2
    unfold Z fluxShiftPairing
    rw [indicator_of_notMem hdom]
    simp [fluxSurfaceTurn,hz]
  let x := fluxShiftPoint G (t (s y),y)
  have hxy : FluxShiftRel L g B (t (s y)) x y :=
    ((flux_shift_maps hsel ha hb.1).2.2.2.1 _ _ _).mpr ⟨hdom,rfl⟩
  obtain ⟨hx',hy'⟩ := hfield.2.2.2.1 _ _ _ hxy
  obtain ⟨he,_,hS,_⟩ := hfield.2.2.1 x hx'
  obtain ⟨_,hv,_,hA⟩ := hfield.2.2.1 y hy'
  have hZ : Z y = f x^2 * β (x,ν x) (v y) / s y := by
    unfold Z fluxShiftPairing
    rw [indicator_of_mem hdom]
    change fluxTurnPair S f N v β x y / s y = _
    rw [fluxTurnPair,indicator_of_mem hS.1,he]
  have h := flux_backward_error hs hd' hK hν hsel ha hL hβ hD hM hval hb hd hf hbound
    hxy (ht' y) hA
  rw [hZ,hv]
  rw [hv] at h
  exact h

end RemovableSingularityLean.IntrinsicFlux
