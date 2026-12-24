/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxMinChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The chord error at the forward endpoint

§5. Use the compact intrinsic ball of radius
one quarter of the increased radius. The minimizing segment
stays within this ball and has length at most three steps.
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
local notation "R" => cappedRadius

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_direction_bridge (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p q : E3} (hp : p ∈ S ∩ V) (hq : q ∈ S)
    {u b r t : ℝ} (hr : 0 < r) (hu : 0 < u) (hub : u = b*r) (hur : 3*u ≤ r/4)
    (hep : fluxRadius S P d k p = r + u)
    (ht : t ∈ Icc 0 (3*u)) (he : D S p q = E t) :
    t ≤ dist p q + 36*b*u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hrad,_⟩ := hsel
  obtain ⟨_,_,_,hk,hS,hA,_⟩ := (hrad (1/4) ⟨by norm_num,le_rfl⟩).2 p hp
  let a := (1/4)*fluxRadius S P d k p
  have ha : t < a := by
    unfold a
    linarith only [ht.2,hep,hu,hur]
  have hc (z) (hz : z ∈ S) (h : D S p z ≤ E a) : gapBaseCurvature S z ≤ 4/r := by
    have hh : a * gapBaseCurvature S z ≤ 1 := hA z hz h
    unfold a at hh
    rw [hep] at hh
    rw [le_div_iff₀ hr]
    linarith only [hh,mul_nonneg hu.le (gapBaseCurvature_nonneg S z)]
  refine (flux_min_chord hs hp.1 hq (by positivity : 0 ≤ 4/r) ht.1 ha he hk
    (fun _ hz => (hS hz).1) hc).trans (add_le_add_right ?_ _)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2)
    (by positivity : 0 ≤ 4/r)).trans_eq ?_
  rw [hub]
  field_simp
  ring

end RemovableSingularityLean.IntrinsicFlux
