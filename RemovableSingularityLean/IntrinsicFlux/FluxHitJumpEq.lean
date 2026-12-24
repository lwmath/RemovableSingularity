/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHitJump
import RemovableSingularityLean.IntrinsicFlux.FluxArcContinue
import Mathlib.Tactic.Positivity

/-!
# Identification of the jump at an arc end

§5. At almost every level the terminal jump
vanishes on the seam and equals the diameter of all incoming
directions at each buffered cut.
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

theorem flux_hit_jump_eq {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    let s := fluxRadius S P d k
    let J := fluxHitJump A T ε b c L g
    ∀ᵐ r : ℝ, ∀ i, 0 < L i r →
      let x := g i (r,L i r)
      s x = r ∧ 0 < r ∧
        (x ∉ fluxInterface S s → J r i = 0) ∧
        (x ∈ fluxInterface S s → closedBall x (13/4*d) ⊆ V →
          J r i = E (Metric.diam (fluxIncoming S s x))) := by
  intro s J
  have hc := flux_arc_continue hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha
  filter_upwards [hc,flux_arc_classify hs hproper ho hd hk hsel ha] with r hr hcl
  intro i hi x
  have he := (hcl i hi).2
  have hp := cappedRadius_pos hs hd (hsel.2.1 i.1.property.1).1
  refine ⟨he.2.1,lt_trans (by positivity) he.1,?_,?_⟩
  · intro hn
    have hc' : c i r = π := (he.2.2.resolve_right (fun h => hn h.2.2.2.1)).1
    unfold J fluxHitJump
    refine tsum_eq_zero_iff.mpr fun m => ?_
    apply indicator_of_notMem
    exact fun h => h.2 hc'
  intro hx hb
  obtain ⟨j,hij,huniq⟩ := (hr i hi).1 (fun _ => hb)
  have he' := (hcl j hij.2.1).1
  rw [← hij.2.2] at he'
  obtain ⟨hu,hv,hdia⟩ := flux_hit_diameter hs hproper ho hd hk hsel he he' hx hb
  have hn : c i r ≠ π := by
    intro heq
    rw [heq] at hu
    rcases (ha.1.1 i.1).1 with h|h <;> simp [h] at hu
  unfold J fluxHitJump
  have hout (m) (hm : m ≠ j) : r ∉ {t | FluxArcNext L g t i m ∧ c i t ≠ π} :=
    fun h => hm (huniq m h.1)
  rw [tsum_eq_single j (fun m hm => indicator_of_notMem (hout m hm) _),
    indicator_of_mem (show r ∈ {t | FluxArcNext L g t i j ∧ c i t ≠ π} from ⟨hij,hn⟩),
    fluxHitVector,fluxHitVector,indicator_of_mem hu,indicator_of_mem hv,hdia]

end RemovableSingularityLean.IntrinsicFlux
