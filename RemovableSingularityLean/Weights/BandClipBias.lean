/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTerminalTerm
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Clipping the bias to its integration interval

§6. At a boundary value the clipped function
has a local extremum. Its differential vanishes whenever it exists.
The identity for fderiv alone makes no differentiability assertion.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}

@[expose] noncomputable def bandClipBias (f : E3 → ℝ) (x : E3) : ℝ :=
  max (1/4) (min (f x) (3/4))

theorem band_clip_bias {f : E3 → ℝ} (hc : ContinuousAt f x) :
    fderiv ℝ (bandClipBias f) x =
      if f x ∈ Ioo (1/4) (3/4) then fderiv ℝ f x else 0 := by
  by_cases h : f x ∈ Ioo (1/4) (3/4)
  · rw [ite_eq_left h]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hc.eventually (Ioo_mem_nhds h.1 h.2)] with y hy
    exact (congrArg (max (1/4)) (min_eq_left hy.2.le)).trans (max_eq_right hy.1.le)
  rw [ite_eq_right h]
  by_cases hl : f x ≤ 1/4
  · have hm : IsLocalMin (bandClipBias f) x := by
      refine Eventually.of_forall fun z => ?_
      change bandClipBias f x ≤ bandClipBias f z
      rw [bandClipBias,max_eq_left ((min_le_left _ _).trans hl)]
      exact le_max_left _ _
    exact hm.fderiv_eq_zero
  have hh : 3/4 ≤ f x := le_of_not_gt (fun hu => h ⟨lt_of_not_ge hl,hu⟩)
  have hm : IsLocalMax (bandClipBias f) x := by
    refine Eventually.of_forall fun z => ?_
    change bandClipBias f z ≤ bandClipBias f x
    unfold bandClipBias
    rw [min_eq_right hh]
    exact max_le_max le_rfl (min_le_right _ _)
  exact hm.fderiv_eq_zero

theorem band_clip_terminal (hf : bandFrame S M δ i x p n s a)
    (hy : y ∈ terminalAtoms s 0 T) :
    fderiv ℝ (bandClipBias (bandTerminalBias a T y)) x =
      if bandTerminalBias a T y x ∈ Ioo (1/4) (3/4) then
        fderiv ℝ (bandTerminalBias a T y) x else 0 := by
  have hc := (hf.2.2.2.2.2.2.2.2.2.2.2.1 y (mem_terminalAtoms.mp hy).1).1.continuousAt
  apply band_clip_bias
  unfold bandTerminalBias
  by_cases h : 0 < y
  · simp only [ite_eq_left h]
    exact continuousAt_const.sub (hc.div_const T)
  simp only [ite_eq_right h]
  exact (continuousAt_const.sub hc).div_const T

end RemovableSingularityLean.Weights
