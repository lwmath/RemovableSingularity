/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxGoodEndpoint
import RemovableSingularityLean.IntrinsicFlux.FluxTurnYoung
import RemovableSingularityLean.IntrinsicFlux.FluxTurnNormalDistance
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Positivity

/-!
# Endpoint cost without the normal graph

§5. At any available endpoint the shifted
curvature integral bounds the full normal increment. On the
complement of the shift domain the signed endpoint term is zero.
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

variable {K Y : Set E3} {H δ c₁ b₁ u : ℝ} {D₁ : E3 → ℝ≥0∞} {B : Set ℝ} {ψ : E3 → ℝ}

theorem flux_bad_endpoint (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hd' : d ≤ 1/8) (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (hb : FluxShiftLevels L g B)
    {β : E3 × E3 → Cov} {m η : ℝ} (hm : 0 ≤ m) (hη : 0 < η)
    (hβ : ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖β p‖ ≤ m)
    {f : E3 → ℝ} (hf : ∀ x ∈ S, f x ≠ 0 → x ∈ V) {x : E3} (hx : x ∈ S) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    let J := fluxShiftIntegral F s (fun z => E (1 + gapBaseCurvature S z)) x
    E |fluxTurnEndpoint F ν β s f x| ≤
      E η * E (f x^2/s x^2) + E ((24*m)^2 / (4*η)) * ((E |f x|)^2 * (J / E (s x))^2) := by
  intro F s J
  by_cases hn : f x = 0
  · simp [fluxTurnEndpoint,hn]
  by_cases hD : (2*π*s x,x) ∈ fluxShiftDomain F
  case neg => simp [fluxTurnEndpoint,hD]
  let y := fluxShiftPoint F (2*π*s x,x)
  have hx' : x ∈ S ∩ V := ⟨hx,hf x hx hn⟩
  have hr : 0 < s x := pos_of_mul_pos_right
    ((hsel.2.2.2.2.2.2.2.2.2.1 (1/4) ⟨by norm_num,le_rfl⟩).2 x hx').1 (by norm_num)
  have hx₀ := flux_turn_ball_half hsel hK hx' hx ((intrinsicEDist_self hx).trans_lt
    (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hr)))
  have hb' : ‖β (x,ν x)‖ ≤ m := hβ _ ⟨hx₀.2,by
    rw [mem_sphere,dist_zero_right]; exact ((hν x hx₀).2.self_of_nhdsWithin hx).1⟩
  refine (flux_endpoint_norm (f := f) hr hb' hD).trans
    (flux_bad_young hm hη hr (norm_nonneg _) ?_)
  have hxy : F (2*π*s x) x y := ((flux_shift_maps hsel ha hb).1.2.2.1 _ _ _).mpr ⟨hD,rfl⟩
  refine (flux_turn_normal_distance hs hd' hK hν hsel ha hb hxy).trans (lintegral_mono ?_)
  intro t
  dsimp only [fluxShiftPull,F]
  by_cases ht : (t,x) ∈ fluxShiftDomain (FluxShiftRel L g B)
  · rw [indicator_of_mem ht,indicator_of_mem ht]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  rw [indicator_of_notMem ht,indicator_of_notMem ht]

end RemovableSingularityLean.IntrinsicFlux
