/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcEnd
import RemovableSingularityLean.IntrinsicFlux.FluxLevelSign
import Mathlib.Tactic.Linarith

/-!
# Opposite oriented signs for the selected arclength coordinates

§5. A nonzero angular column fixes the sign uniquely.
Thus the signs in the arc charts and in the two-arrival argument agree.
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

theorem flux_arc_sign {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) :
    let Z := fluxContributing S P V d k
    let τ := fun p => fluxClosedStop (T p)
    let s := fluxRadius S P d k
    let y := fun p θ => (A p (τ p θ,θ)).1
    let b := fun p θ => (A p (τ p θ,θ)).2
    ∀ p r : Z, ∀ θ ∈ Ioo (-π) π, ∀ φ ∈ Ioo (-π) π,
      y p θ = y r φ → b p θ ≠ b r φ → ¬ fluxVertex S s (y p θ) →
      deriv (τ p) θ ≠ 0 → (ε p * deriv (τ p) θ) * (ε r * deriv (τ r) φ) < 0 := by
  intro Z τ s y v
  refine flux_level_sign hs hproper ho hd hd' hk hK hsel hν ε
    (fun p => (ha.1.1 p).1) ?_
  intro p
  obtain ⟨η,_,he⟩ := flux_turn_orientation hs hproper ho hd hd' hK hsel
    p.property hν hG hsmall hGauss
  let q : Q := (d,0)
  let Y := D (fun z => (A p z).1) q (0,1)
  let w := tubeCross (ν (A p q).1) (A p q).2
  have ht : q.1 ∈ Ioo 0 (2*d) := ⟨hd,by change d < 2*d; linarith⟩
  have hu : Y = (η * ‖Y‖) • w := (he q ht).2.1
  have hv : Y = (ε p * ‖Y‖) • w := ((ha.1.1 p).2.2 q ht).1
  have hpos : 0 < ‖Y‖ := (half_pos hd).trans_le (he q ht).2.2.2
  have hn : w ≠ 0 := by
    intro hz
    rw [hz,smul_zero] at hu
    exact (norm_pos_iff.mp hpos) hu
  have hu' := mul_right_cancel₀ hpos.ne' (smul_left_injective ℝ hn (hu.symm.trans hv))
  subst η
  exact he

end RemovableSingularityLean.IntrinsicFlux
