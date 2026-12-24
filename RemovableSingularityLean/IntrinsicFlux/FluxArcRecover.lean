/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcEnd
import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
import RemovableSingularityLean.IntrinsicFlux.FluxTurnContinuous
import Mathlib.Tactic.Ring

/-!
# Recovering an arc from its oriented endpoint

§5. The open angular intervals recover a positive
length arc at a transverse cut or either side of the seam. Periodicity
identifies the seam positions for both choices of orientation.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real ContDiff
open FiniteGenus

local notation "Q" => ℝ × ℝ

theorem flux_arc_recover {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} {ε : fluxContributing S P V d k → ℝ}
    {a : fluxContributing S P V d k → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) :
    let Z := fluxContributing S P V d k
    let l := fun p : Z => k * cappedRadius S d p / 20
    let s := fluxRadius S P d k
    ∀ (p : Z) (r : ℝ) (start : Bool) (u : ℝ) (x : E3),
      FluxArcEnd S s (A p) (T p) (ε p) (l p) r start u x →
      ∃ n, 0 < L (p,n) r ∧ (if start then b (p,n) r = u ∧ g (p,n) (r,0) = x
        else c (p,n) r = u ∧ g (p,n) (r,L (p,n) r) = x) := by
  intro Z l s p r start u x hx
  let B := fun n => b (p,n) r
  let C := fun n => c (p,n) r
  let I := fluxOpenAngles (ε p) (l p) (T p) r
  have hε := (ha.1.1 p).1
  obtain ⟨hl,_,hcase⟩ := hx
  obtain ⟨hi,_,hg,_⟩ := (ha.2 p).2 r
  dsimp only at hg
  change I = ⋃ n, Ioo (B n) (C n) at hi
  have hpos (n) (hn : B n < C n) : 0 < L (p,n) r := by
    rw [(hg n).1]
    exact sub_pos.mpr ((a p r).strictMono hn)
  have hend (n) (hn : B n < C n) : -π ≤ B n ∧ C n ≤ π ∧ B n ∉ I ∧ C n ∉ I := by
    obtain ⟨hb,hc,hb',hc',_⟩ := (hg n).2.1 (hpos n hn)
    exact ⟨hb,hc,hb',hc'⟩
  have hdata : (∃ n, B n < C n ∧ (if start then B n else C n) = u) ∧
      (r-l p ∈ Ioo 0 (2*d) → (A p (r-l p,ε p*u)).1 = x) := by
    rcases hcase with ⟨hu,hr,hx',_⟩ | ⟨hθ,hr,hx',_,_,hτ,hsign⟩
    · obtain ⟨_,hper,hc,_⟩ := flux_turn_continuous hs hproper ho hd hk hsel p.property
      have he := (flux_turn_lipschitz hs hproper ho hd hk hsel p.property).2.2.2.1
      obtain ⟨hb,hc'⟩ := flux_open_seam_ends hε hl hi hend hc he hr
      constructor
      · rw [hu]
        cases start
        · exact hc'
        exact hb
      intro ht
      have hp := hper (r-l p) ht (-π)
      rw [show -π + 2 * π = π by ring] at hp
      have heq : (A p (r-l p,-π)).1 = (A p (r-l p,π)).1 := congrArg Prod.fst hp.symm
      rw [hu,hx']
      cases start <;> rcases hε with h | h <;> simp [h,heq]
    have hne : deriv (fluxClosedStop (T p)) (ε p*u) ≠ 0 := by
      intro hz
      simp [hz] at hsign
    obtain ⟨hb,hc⟩ := flux_open_ends hε hl hi hend hθ hr hτ hne
    constructor
    · have heq : ε p * (ε p * u) = u := by rcases hε with h | h <;> simp [h]
      rw [heq] at hb hc
      cases start
      · exact hc hsign
      exact hb hsign
    intro _
    rw [hx',← hr,add_sub_cancel_left]
  obtain ⟨⟨n,hn,hu⟩,hval⟩ := hdata
  have hL := hpos n hn
  obtain ⟨_,_,_,_,ht,_,hb,hc⟩ := (hg n).2.1 hL
  refine ⟨n,hL,?_⟩
  cases start
  · have he : c (p,n) r = u := hu
    exact ⟨he,hc.trans (by rw [he]; exact hval ht)⟩
  have he : b (p,n) r = u := hu
  exact ⟨he,hb.trans (by rw [he]; exact hval ht)⟩

end RemovableSingularityLean.IntrinsicFlux
