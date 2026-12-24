/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxClosedLevel
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnCircle
import RemovableSingularityLean.IntrinsicFlux.FluxCircleTravel
import Mathlib.Tactic.Positivity

/-!
# The trajectory parametrized by the fraction of a turn

§5. Follow the actual walk, endpoints included,
at a constant fraction of its total length. The radius is unchanged
all along this trajectory.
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
local notation "D" => intrinsicEDist

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}


/-- A continuous turn together with its simultaneous position bound. -/
@[expose] def FluxTurnPath (S V : Set E3) (s : E3 → ℝ) (ν : E3 → E3)
    (x y : E3) (δ : ℝ) (γ : ℝ → E3) : Prop :=
  let e := fluxDirection S s x
  γ 0 = x ∧ γ 1 = y ∧ ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) (S ∩ V) ∧
    ∀ t ∈ Icc 0 1, s (γ t) = s x ∧
      dist (γ t) (fluxCircle (s x) (t*(2*π)*s x) x e (tubeCross (ν x) e)) ≤ 3*s x*δ

theorem flux_turn_path {K : Set E3} {H : ℝ} (hs : embedded_surface S) (hd : 0 < d)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} {x y : E3} {δ : ℝ} {D₁ : E3 → ℝ≥0∞}
    (hr : 0 < fluxRadius S P d k x) (hD : D₁ x < E δ)
    (hxy : FluxShiftRel L g B (2*π*fluxRadius S P d k x) x y)
    (hc : let r := fluxRadius S P d k x
      let e := fluxDirection S (fluxRadius S P d k) x
      ∀ t ∈ Icc 0 (2*π*r), ∀ z, FluxCircleReach L g B t x z →
        dist z (fluxCircle r t x e (tubeCross (ν x) e)) ≤ 3*r*(D₁ x).toReal) :
    ∃ γ, FluxTurnPath S V (fluxRadius S P d k) ν x y δ γ := by
  let r := fluxRadius S P d k x
  let l := 2*π*r
  have hl : 0 < l := by unfold l r; positivity
  obtain ⟨γ,h₀,h₁,hγ,hreach⟩ := flux_circle_travel ha hxy
  let q := fun t => t*l
  have hq : MapsTo q (Icc 0 1) (Icc 0 l) := fun _ h =>
    ⟨mul_nonneg h.1 hl.le,mul_le_of_le_one_left hl.le h.2⟩
  have hh (t) (ht : t ∈ Icc 0 1) := flux_reach_level hs hd hsel ha (hreach _ (hq ht))
  refine ⟨γ ∘ q,by simp [q,h₀],by simpa [q,l,r] using h₁,
    hγ.continuousOn.comp (continuous_id.mul continuous_const).continuousOn hq,
    fun _ h => (hh _ h).1,fun t ht => ⟨(hh _ ht).2,?_⟩⟩
  have hδ : 0 < δ := ENNReal.ofReal_pos.mp (bot_le.trans_lt hD)
  have he := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hD.le).trans_eq
    (ENNReal.toReal_ofReal hδ.le)
  rw [mul_assoc t (2*π)]
  exact (hc _ (hq ht) _ (hreach _ (hq ht))).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

end RemovableSingularityLean.IntrinsicFlux
