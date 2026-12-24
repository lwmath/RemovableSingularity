/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHitJumpEq
import RemovableSingularityLean.IntrinsicFlux.FluxArcUnique
import RemovableSingularityLean.IntrinsicFlux.FluxArcClassify
import RemovableSingularityLean.IntrinsicFlux.FluxTurnContinuous
import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Velocity differences between consecutive level arcs

§5. At a cut the two velocities occur in the summand
for the prescribed successor. At the seam the initial label is
unique and periodicity identifies the two velocities.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped ENNReal Real

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

theorem flux_circle_ends {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    let l := fun p => k * cappedRadius S d p / 20
    let J := fluxHitJump A T ε b c L g
    ∀ᵐ r : ℝ, ∀ i j, FluxArcNext L g r i j →
      E ‖(A i.1 (r-l i.1,ε i.1*c i r)).2 - (A j.1 (r-l j.1,ε j.1*b j r)).2‖ ≤ J r i := by
  intro l J
  filter_upwards [flux_arc_classify hs hproper ho hd hk hsel ha] with r hcl
  intro i j hij
  have hi := (hcl i hij.1).2
  have hj := (hcl j hij.2.1).1
  rw [← hij.2.2] at hj
  rcases hi with ⟨hl,hs',⟨hc,hr,hx,hn⟩|⟨hu,hr,_,hcut,_⟩⟩
  · obtain ⟨he,hb⟩ := flux_arc_unique hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha
      i.1 j.1 r true (-π) (b j r) _ ⟨hl,hs',Or.inl ⟨rfl,hr,hx,hn⟩⟩ hj
    have ht : r-l i.1 ∈ Ioo 0 (2*d) :=
      ((((ha.2 i.1).2 r).2.2.1 i.2).2.1 hij.1).2.2.2.2.1
    have hper := (flux_turn_continuous hs hproper ho hd hk hsel i.1.property).2.1
    have hv : (A i.1 (r-l i.1,π)).2 = (A i.1 (r-l i.1,-π)).2 := by
      exact congrArg Prod.snd (by simpa only [two_mul,neg_add_cancel_left] using (hper _ ht (-π)))
    change c i r = π at hc
    rw [hc,← hb,← he]
    rcases (ha.1.1 i.1).1 with h|h <;> simp [h,hv]
  obtain ⟨hv,hr',_⟩ := hj.2.2.resolve_left (fun h => h.2.2.2 hcut)
  have hn : c i r ≠ π := by
    intro heq
    rw [heq] at hu
    rcases (ha.1.1 i.1).1 with h|h <;> simp [h] at hu
  have hvel (p : fluxContributing S P V d k) (θ : ℝ) (hθ : θ ∈ Ioo (-π) π)
      (ht : l p + fluxClosedStop (T p) θ = r) :
      (A p (r-l p,θ)).2 = fluxHitVector A T p θ := by
    have he := (flux_turn_lipschitz hs hproper ho hd hk hsel p.property).2.2.1
    rw [← ht,add_sub_cancel_left,he (Ioo_subset_Ioc_self hθ),fluxHitVector,indicator_of_mem hθ]
    rfl
  rw [hvel i.1 _ hu hr,hvel j.1 _ hv hr']
  unfold J fluxHitJump
  refine le_trans ?_ (le_tsum _ j)
  rw [indicator_of_mem (show r ∈ {t | FluxArcNext L g t i j ∧ c i t ≠ π} from ⟨hij,hn⟩)]

end RemovableSingularityLean.IntrinsicFlux
