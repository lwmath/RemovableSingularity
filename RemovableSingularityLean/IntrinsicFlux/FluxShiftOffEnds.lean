/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftReach
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalk
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Linarith

/-!
# Avoiding terminal positions in translations

§5. For fixed starting position, at most countably
many displacements end at cuts or seams. For fixed displacement the
same holds for starting positions. Both assertions include all laps.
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

/-- The endpoint cannot be a terminal position in either orientation. -/
@[expose] def FluxShiftOffEnds {ι : Type} (L : ι → ℝ) (i : ι) (x t : ℝ) : Prop :=
  ∀ p : List ι, x + t ≠ (p.map L).sum ∧ (L i - x) + t ≠ (p.map L).sum

variable {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop} {γ : ι → ℝ → E3}

theorem flux_shift_off_ends [Countable ι] (L : ι → ℝ) (i : ι) :
    (∀ x, ∀ᵐ t : ℝ, FluxShiftOffEnds L i x t) ∧ (∀ t, ∀ᵐ x : ℝ, FluxShiftOffEnds L i x t) := by
  constructor
  · intro x
    refine ae_all_iff.mpr fun p => ?_
    have h (u : ℝ) := measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) u)
    filter_upwards [h ((p.map L).sum - x),h ((p.map L).sum - (L i - x))] with t ht hu
    simp only [mem_singleton_iff] at ht hu
    exact ⟨fun he => ht (by linarith only [he]),fun he => hu (by linarith only [he])⟩
  intro t
  refine ae_all_iff.mpr fun p => ?_
  have h (u : ℝ) := measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) u)
  filter_upwards [h ((p.map L).sum - t),h (L i + t - (p.map L).sum)] with x hx hu
  simp only [mem_singleton_iff] at hx hu
  exact ⟨fun he => hx (by linarith only [he]),fun he => hu (by linarith only [he])⟩

theorem flux_shift_interior (hfin : {i | 0 < L i}.Finite)
    (hγ : ∀ i u v, 0 ≤ u → u ≤ v → v ≤ L i → dist (γ i u) (γ i v) ≤ v-u)
    {t x : ℝ} {i : ι} (ht : 0 ≤ t) (hx : x ∈ Ioo 0 (L i))
    (hreg : ∀ p : List ι, x+t ≠ (p.map L).sum)
    (hnext : ∀ j, 0 < L j → dist (γ i x) (γ j (L j)) ≤ t →
      ∃ k, R j k ∧ 0 < L k ∧ γ j (L j) = γ k 0) :
    ∃ p j y, FluxShiftWalk L R t p i j x y := by
  obtain ⟨p,j,y,hh,hl,hc,hL,_,hy,he⟩ := flux_shift_reach hfin hγ ht hx hnext
  refine ⟨p,j,y,hh,hl,hc,hL,hx,⟨hy.1,hy.2.lt_of_ne ?_⟩,he⟩
  intro h
  exact hreg p (by rw [he,h,sub_add_cancel])

end RemovableSingularityLean.IntrinsicFlux
