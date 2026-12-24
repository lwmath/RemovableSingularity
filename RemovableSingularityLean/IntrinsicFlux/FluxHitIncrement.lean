/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftHitSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Cost increment at an individual crossing

§5. The cost at the exact crossing time still excludes
that visit. Adding its weight gives a lower bound at every later
time, with no restriction on the other visits.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set
open scoped ENNReal

variable {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop} {t T : ℝ}

private theorem flux_hit_term_mono (ht : t ≤ T) (w : ι → ℝ≥0∞) (i j : ι)
    (p : List ι) (x : ℝ) :
    {u | FluxShiftHit L R t p i j u}.indicator (fun _ => w j) x ≤
      {u | FluxShiftHit L R T p i j u}.indicator (fun _ => w j) x := by
  by_cases hx : x ∈ {u | FluxShiftHit L R t p i j u}
  · have hy : x ∈ {u | FluxShiftHit L R T p i j u} := by
      obtain ⟨hi,hj,hc,hL,hu,hd⟩ := hx
      exact ⟨hi,hj,hc,hL,hu,hd.1,hd.2.trans_le ht⟩
    rw [indicator_of_mem hx,indicator_of_mem hy]
  rw [indicator_of_notMem hx]
  exact zero_le

theorem flux_hit_monotone (ht : t ≤ T) (w : ι → ℝ≥0∞) (i : ι) (x : ℝ) :
    fluxShiftCost L R t w i x ≤ fluxShiftCost L R T w i x :=
  tsum_le_tsum fun j => tsum_le_tsum fun p => flux_hit_term_mono ht w i j p x

theorem flux_hit_increment {i j : ι} {x : ℝ} {p : List ι} (h : FluxShiftHit L R T p i j x)
    (w : ι → ℝ≥0∞) :
    fluxShiftCost L R ((p.map L).sum - x) w i x + w j ≤ fluxShiftCost L R T w i x := by
  let d := (p.map L).sum - x
  let F := fun s (z : ι × List ι) =>
    {u | FluxShiftHit L R s z.2 i z.1 u}.indicator (fun _ => w z.1) x
  let G := ({(j,p)} : Set (ι × List ι)).indicator (fun _ => w j)
  have hF (s) : (∑' z, F s z) = fluxShiftCost L R s w i x := tsum_prod'
  have hG : (∑' z, G z) = w j := by
    rw [tsum_eq_single (j,p)]
    · exact indicator_of_mem (mem_singleton _) _
    exact fun _ hz => indicator_of_notMem hz _
  rw [← hF,← hF,← hG,← tsum_add]
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z = (j,p)
  · subst z
    have hn : x ∉ {u | FluxShiftHit L R d p i j u} := fun hx => lt_irrefl d hx.2.2.2.2.2.2
    have hh : x ∈ {u | FluxShiftHit L R T p i j u} := h
    change {u | FluxShiftHit L R d p i j u}.indicator (fun _ => w j) x + G (j,p) ≤
      {u | FluxShiftHit L R T p i j u}.indicator (fun _ => w j) x
    rw [indicator_of_notMem hn,zero_add,indicator_of_mem hh]
    exact le_of_eq (indicator_of_mem (mem_singleton _) _)
  have hz' : G z = 0 := indicator_of_notMem hz _
  rw [hz',add_zero]
  exact flux_hit_term_mono h.2.2.2.2.2.2.le w i z.1 z.2 x

end RemovableSingularityLean.IntrinsicFlux
