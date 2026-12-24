/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftOffEnds
import Mathlib.Tactic.Linarith

/-!
# Backward translations ending in the interior

§5. Reverse the orientation of every arc and use
the inverse matching. The same exceptional distances handle both
orientations.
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

theorem flux_shift_interior_backward {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop}
    {γ : ι → ℝ → E3} (hfin : {i | 0 < L i}.Finite)
    (hγ : ∀ i u v, 0 ≤ u → u ≤ v → v ≤ L i → dist (γ i u) (γ i v) ≤ v-u)
    {t x : ℝ} {i : ι} (ht : 0 ≤ t) (hx : x ∈ Ioo 0 (L i))
    (hreg : ∀ p : List ι, (L i - x)+t ≠ (p.map L).sum)
    (hprev : ∀ j, 0 < L j → dist (γ i x) (γ j 0) ≤ t →
      ∃ k, R k j ∧ 0 < L k ∧ γ k (L k) = γ j 0) :
    ∃ p j y, FluxShiftWalk L R t p j i y x := by
  let β := fun j u => γ j (L j - u)
  have hh (j u v) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L j) :
      dist (β j u) (β j v) ≤ v-u := by
    rw [dist_comm]
    exact (hγ j _ _ (sub_nonneg.mpr hv) (sub_le_sub_left huv _) (sub_le_self _ hu)).trans_eq
      (by linarith only)
  have hstep (j) (hj : 0 < L j) (hd : dist (β i (L i-x)) (β j (L j)) ≤ t) :
      ∃ k, R k j ∧ 0 < L k ∧ β j (L j) = β k 0 := by
    simp only [β,sub_sub_cancel,sub_self] at hd
    obtain ⟨k,hk,hk',he⟩ := hprev j hj hd
    exact ⟨k,hk,hk',by simpa only [β,sub_self,sub_zero] using he.symm⟩
  have hx' : L i - x ∈ Ioo 0 (L i) := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
  obtain ⟨p,j,y,hp⟩ := flux_shift_interior (R := fun j k => R k j) hfin hh ht hx' hreg hstep
  exact ⟨p.reverse,j,L j - y,by simpa only [sub_sub_cancel] using flux_shift_walk_reverse hp⟩

end RemovableSingularityLean.IntrinsicFlux
