/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCovectorArc

/-!
# Changing the covector under a backward shift

§5. The same fixed vector is used in each local
estimate and at both ends of the walk. Its norm factors out of
the arclength integral even if that integral is infinite.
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


theorem flux_covector_back {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {β : E3 × E3 → Cov} {L₀ : ℝ} (hL : 0 ≤ L₀) (hβ : ContDiff ℝ ∞ β)
    (hD : ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖D β p‖ ≤ L₀)
    {B : Set ℝ} (hb : FluxShiftLevels L g B)
    {t : ℝ} {x y : E3} (h : FluxShiftRel L g B t x y)
    (ht : t ≤ 2*π*fluxRadius S P d k y) (z : E3) :
    let G := fun t x y => FluxShiftRel L g B t y x
    let s := fluxRadius S P d k
    let H₀ := fun x => E (1 + gapBaseCurvature S x)
    E |β (y,ν y) z - β (x,ν x) z| ≤
      E (L₀ * ‖z‖) * fluxShiftIntegral G s H₀ y := by
  intro G s H₀
  let c₀ := E (L₀ * ‖z‖)
  let w := fun p => c₀ * H₀ p
  have hh (r) (_ : r ∈ B) : FluxArcBound L g (fun p => β (p,ν p) z) w r :=
    flux_covector_arc hs hd' hK hν hsel ha hL hβ hD z r
  have he := flux_shift_variation hh (flux_shift_maps hsel ha hb).2
    (Or.inr (mem_singleton _)) ht h
  rw [abs_sub_comm]
  refine he.trans_eq ?_
  unfold fluxShiftIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  change (fluxShiftDomain G).indicator (w ∘ fluxShiftPoint G) (u,y) =
    c₀ * (fluxShiftDomain G).indicator (H₀ ∘ fluxShiftPoint G) (u,y)
  by_cases hu : (u,y) ∈ fluxShiftDomain G
  · rw [indicator_of_mem hu,indicator_of_mem hu]
    rfl
  rw [indicator_of_notMem hu,indicator_of_notMem hu,mul_zero]

end RemovableSingularityLean.IntrinsicFlux
