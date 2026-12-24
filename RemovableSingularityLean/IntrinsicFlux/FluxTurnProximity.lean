/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSeparation
import RemovableSingularityLean.IntrinsicFlux.FluxMinChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Intrinsic proximity from ambient proximity along a turn

§5. Up to s/8, the minimizing chord bounds intrinsic
distance by twice the ambient distance. The intermediate value theorem
prevents two moving points from leaving this range.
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

theorem flux_turn_local_distance (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p q : E3} (hp : p ∈ S ∩ V) (hq : q ∈ S)
    {r : ℝ} (hr : 0 < r) (he : fluxRadius S P d k p = r)
    (h : D S p q ≤ E (r/8)) : D S p q ≤ E (2 * dist p q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hrad,_⟩ := hsel
  obtain ⟨_,_,_,hk,hS,hA,_⟩ := (hrad (1/4) ⟨by norm_num,le_rfl⟩).2 p hp
  let t := (D S p q).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have heq : D S p q = E t := (ENNReal.ofReal_toReal
    (h.trans_lt ENNReal.ofReal_lt_top).ne).symm
  rw [heq,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  let a := (1/4)*fluxRadius S P d k p
  have ha : t < a := by
    unfold a
    linarith only [h,he,hr]
  have hc (z) (hz : z ∈ S) (hd : D S p z ≤ E a) : gapBaseCurvature S z ≤ 4/r := by
    have hh : a * gapBaseCurvature S z ≤ 1 := hA z hz hd
    unfold a at hh
    rw [he] at hh
    rw [le_div_iff₀ hr]
    linarith only [hh]
  have hch := flux_min_chord hs hp.1 hq (by positivity : 0 ≤ 4/r) ht ha heq hk
    (fun _ hz => (hS hz).1) hc
  have hsmall : 4/r*t^2 ≤ t/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hr two_pos]
    linarith only [mul_le_mul_of_nonneg_right h ht]
  exact heq.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hch,hsmall]))

theorem flux_turn_proximity (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {γ η : ℝ → E3} (hg : ContinuousOn γ (Icc 0 1)) (hh : ContinuousOn η (Icc 0 1))
    (hγ : MapsTo γ (Icc 0 1) (S ∩ V)) (hη : MapsTo η (Icc 0 1) S)
    {r a : ℝ} (hr : 0 < r) (he : ∀ t ∈ Icc 0 1, fluxRadius S P d k (γ t) = r)
    (hstart : D S (γ 0) (η 0) ≤ E (r/8)) (ha : a < r/16)
    (hclose : ∀ t ∈ Icc 0 1, dist (γ t) (η t) ≤ a) :
    ∀ t ∈ Icc 0 1, D S (γ t) (η t) ≤ E (2*a) := by
  let f := fun t => D S (γ t) (η t)
  have hc := flux_turn_separation hs hg hh (hγ.mono_right inter_subset_left) hη
  have hle (t) (ht : t ∈ Icc (0:ℝ) 1) (h : f t ≤ E (r/8)) : f t ≤ E (2*a) :=
    (flux_turn_local_distance hs hsel (hγ ht) (hη ht) hr (he t ht) h).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hclose t ht) two_pos.le))
  intro t ht
  apply hle t ht
  by_contra! h
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
    (show E (r/8) ∈ Icc (f 0) (f t) from ⟨hstart,h.le⟩)
  have hb : E (r/8) ≤ E (2*a) := hu'.symm.trans_le (hle u ⟨hu.1,hu.2.trans ht.2⟩ hu'.le)
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < r/8)).mpr
    (by linarith only [ha] : 2*a < r/8)).not_ge hb

end RemovableSingularityLean.IntrinsicFlux
