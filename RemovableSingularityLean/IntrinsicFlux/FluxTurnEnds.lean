/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxMovingPair
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnNormalDistance
import RemovableSingularityLean.IntrinsicFlux.FluxTurnOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compatibility of the full-turn endpoints

§5. Use the actual return map. For each pair
of overlapping starting balls the intrinsic distance comparison
applies along both trajectories at the same fraction of a turn.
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


/-- Endpoint estimates on a common set of starts. The parameter c
is the radius fraction for comparing directions. -/
@[expose] def FluxTurnEnds (S V Y : Set E3) (ν : E3 → E3) (s : E3 → ℝ)
    (F : ℝ → E3 → E3 → Prop) (D₁ : E3 → ℝ≥0∞) (δ c : ℝ) : Prop :=
  let y := fun x => fluxShiftPoint F (2*π*s x,x)
  (∀ x ∈ Y, x ∈ S ∩ V ∧ y x ∈ S ∩ V ∧ s (y x) = s x ∧ 0 < s x ∧
    F (2*π*s x) x (y x) ∧ D₁ x < E δ ∧ dist (y x) x ≤ 3*s x * (D₁ x).toReal ∧
    ‖ν (y x) - ν x‖ ≤ (D₁ x).toReal ∧
    E ‖ν (y x) - ν x‖ ≤ ∫⁻ u in Ioc 0 (2*π*s x),
      fluxShiftPull F s (fun _ => u) (fun w => E (gapBaseCurvature S w)) x) ∧
  ∀ b₁ ∈ Ioc (0:ℝ) (1/8), 3*b₁ ≤ c → 3*b₁ ≤ δ →
    ∀ x ∈ Y, ∀ z ∈ Y, (∃ w, D S x w ≤ E (b₁*s x) ∧ D S z w ≤ E (b₁*s z)) →
      s z ≤ 2*s x ∧ D S x z ≤ E (3*b₁*s x) ∧ D S (y x) (y z) ≤ E (56*δ*s x)

theorem flux_turn_ends {K : Set E3} {H : ℝ} (hs : embedded_surface S) (hd : 0 < d)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {B : Set ℝ} (hb : FluxShiftLevels L g B)
    {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) (1/512)) {J : E3 → ℝ≥0∞} {c₁ : ℝ} {Y : Set E3} :
    let s := fluxRadius S P d k
    let e := fluxDirection S s
    let F := FluxShiftRel L g B
    let D₁ := fluxTurnDefect S s F J
    let y := fun x => fluxShiftPoint F (2*π*s x,x)
    (∀ x ∈ Y, x ∉ fluxInterface S s ∧ ‖e x‖ = 1 ∧ 0 < s x ∧ D₁ x < E δ ∧
      (∀ z ∈ S, D S x z ≤ E (c₁*s x) → z ∉ fluxInterface S s → ‖e z - e x‖ < δ) ∧
      F (2*π*s x) x (y x) ∧ dist (y x) x ≤ 3*s x * (D₁ x).toReal ∧
      ∀ t ∈ Icc 0 (2*π*s x), ∀ z, FluxCircleReach L g B t x z →
        dist z (fluxCircle (s x) t x (e x) (tubeCross (ν x) (e x))) ≤ 3*s x * (D₁ x).toReal) →
    FluxTurnEnds S V Y ν s F D₁ δ c₁ := by
  intro s e F D₁ y hY
  have hp (x) (hx : x ∈ Y) : ∃ γ, FluxTurnPath S V s ν x (y x) δ γ := by
    obtain ⟨_,_,hr,hD,_,hF,_,hc⟩ := hY x hx
    exact flux_turn_path hs hd hsel ha hr hD hF hc
  have hm (x) (hx : x ∈ Y) : x ∈ S ∩ V ∧ y x ∈ S ∩ V ∧ s (y x) = s x := by
    obtain ⟨γ,h₀,h₁,_,hmap,hlevel⟩ := hp x hx
    exact ⟨h₀ ▸ hmap (left_mem_Icc.mpr zero_le_one),h₁ ▸ hmap (right_mem_Icc.mpr zero_le_one),
      h₁ ▸ (hlevel _ (right_mem_Icc.mpr zero_le_one)).1⟩
  constructor
  · intro x hx
    obtain ⟨hx',hy,he⟩ := hm x hx
    obtain ⟨_,_,hr,hD,_,hF,hpos,_⟩ := hY x hx
    have hlt : D₁ x < 1 := hD.trans_le
      ((ENNReal.ofReal_le_ofReal (show δ ≤ 1 by linarith only [hδ.2])).trans_eq ENNReal.ofReal_one)
    exact ⟨hx',hy,he,hr,hF,hD,hpos,flux_turn_normal_defect hs hd' hK hν hsel ha hb hF hlt,
      flux_turn_normal_distance hs hd' hK hν hsel ha hb hF⟩
  intro b₁ hb₁ hc₁ hsmall x hx z hz hover
  obtain ⟨hr,hxz,hc⟩ := flux_turn_overlap hsel (hm x hx).1 (hm z hz).1 hb₁ hc₁ hover
  obtain ⟨γ,hγ⟩ := hp x hx
  obtain ⟨η,hη⟩ := hp z hz
  obtain ⟨_,_,hx',_,hnear,_⟩ := hY x hx
  obtain ⟨hn,he,hz',_⟩ := hY z hz
  have hd' := hxz.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsmall hx'.le))
  exact ⟨hr,hxz,(flux_moving_pair hs hsel hK hν hδ hγ hη hx' hz' hd' he
    (hnear z (hm z hz).1.1 hc hn).le).2⟩

end RemovableSingularityLean.IntrinsicFlux
