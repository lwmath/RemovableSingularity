/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngleChart
public import RemovableSingularityLean.IntrinsicFlux.FluxEndpointFiber
import Mathlib.Tactic.Positivity

/-!
# The jump factor for each pair of terminal rays

§5. Apply the polar formula to two different
parameters over one point. Either ordering is allowed. No choice
of an orientation for the surface or the arc enters the identity.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

/-- The polar inverse on one terminal ray. The angle is a real
coordinate near the given angle even at the seam. -/
@[expose] def FluxAngleChart (S : Set E3) (s : E3 → ℝ)
    (A : Q → E3 × E3) (q : Q) (G : E3 → Q) : Prop :=
  let X := fun z => (A z).1
  let e := (A q).2
  G (X q) = q ∧ ContDiffAt ℝ 1 G (X q) ∧
  (∀ᶠ z in 𝓝 q, G (X z) = z) ∧ (∀ᶠ y in 𝓝[S] (X q), X (G y) = y) ∧
  MassTangent S (X q) e ∧ ‖e‖ = 1 ∧
  ∀ {γ : ℝ → E3} {t : ℝ}, γ t = X q → DifferentiableAt ℝ γ t →
    DifferentiableAt ℝ (s ∘ γ) t → (∀ᶠ r in 𝓝 t, γ r ∈ S) →
    ⟪e,deriv γ t⟫ = deriv (s ∘ γ) t ∧
    ∀ v, MassTangent S (X q) v → ‖v‖ = 1 → ⟪v,deriv γ t⟫ = deriv (s ∘ γ) t → e ≠ v →
      |deriv (fun r => (G (γ r)).2) t| * ‖fderiv ℝ X q (0,1)‖ =
        ‖e - v‖ / 2 * ‖deriv γ t‖

theorem flux_angle_pair {S : Set E3} {s : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {J : Set (E3 × ℝ)} {q r : E3 × ℝ}
    {G : E3 × ℝ → E3 → Q}
    (hi : InjOn (fluxEndpoint A T) J)
    (hc : ∀ q ∈ J, FluxAngleChart S s (A q.1) (T q.1 q.2,q.2) (G q))
    (hq : q ∈ J) (hr : r ∈ J) (hne : q ≠ r) :
    let Y := fluxEndpoint A T
    let X := fun z => (A q.1 z).1
    (Y q).1 = (Y r).1 →
    ∀ {γ : ℝ → E3} {t : ℝ}, γ t = (Y q).1 → DifferentiableAt ℝ γ t → deriv γ t ≠ 0 →
      DifferentiableAt ℝ (s ∘ γ) t → (∀ᶠ u in 𝓝 t, γ u ∈ S) →
      let α := fun u => (G q (γ u)).2
      deriv α t ≠ 0 ∧
      |deriv α t| * ‖fderiv ℝ X (T q.1 q.2,q.2) (0,1)‖ =
        ‖(Y q).2 - (Y r).2‖ / 2 * ‖deriv γ t‖ := by
  intro Y X he γ t ht hg hd hs hm α
  have hv : (Y q).2 ≠ (Y r).2 := fun h => hne (hi hq hr (Prod.ext he h))
  obtain ⟨_,_,_,_,_,_,hq'⟩ := hc q hq
  obtain ⟨_,_,_,_,hr',hn,he'⟩ := hc r hr
  have ht' : MassTangent S (Y q).1 (Y r).2 := he.symm ▸
    (show MassTangent S (Y r).1 (Y r).2 from hr')
  have hj := (hq' ht hg hs hm).2 _ ht' hn (he' (ht.trans he) hg hs hm).1 hv
  refine ⟨?_,hj⟩
  have hh : 0 < |deriv α t| * ‖fderiv ℝ X (T q.1 q.2,q.2) (0,1)‖ :=
    (mul_pos (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)))
      (norm_pos_iff.mpr hd)).trans_eq hj.symm
  intro hz
  rw [hz,abs_zero,zero_mul] at hh
  exact lt_irrefl _ hh

end RemovableSingularityLean.IntrinsicFlux
