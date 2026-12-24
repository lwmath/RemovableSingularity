/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDirectionWindow
import RemovableSingularityLean.IntrinsicFlux.FluxShortChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Opposite segments of equal length

§5. Use the same length at the two points.
The radius increases by that length on one segment and decreases
by it on the other. The angular comparison uses the actual
single-valued direction at both starting points.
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

theorem flux_direction_forward (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {x : E3} (hx : x ∈ S ∩ V) (he : x ∈ fluxEarly S P V d k A T)
    {b u : ℝ} (hu : 0 < u) (hub : u = b*fluxRadius S P d k x)
    (hur : 3*u ≤ fluxRadius S P d k x / 4) :
    let s := fluxRadius S P d k
    let v := fluxDirection S s x
    x ∉ fluxInterface S s ∧ ‖v‖ = 1 ∧ ∃ p ∈ S, D S x p ≤ E u ∧
      s p = s x + u ∧ ‖p-x-u • v‖ ≤ 4*b*u := by
  obtain ⟨p,hp,q,hq,hT,rfl⟩ := he
  intro s v
  let γ := fun t => (A p (t,q.2)).1
  let W := fun t => (A p (t,q.2)).2
  obtain ⟨hr,ht,_,hi,he,hg⟩ := flux_direction_window hs hd hk hsel hp hq
  have hw : q.1 < T p q.2 := by linarith only [hr,ht,hT]
  have hw' : q.1+u ≤ T p q.2 := by linarith only [hur,ht,hT,hu]
  have h₀ : 0 ≤ q.1 := by linarith only [hr,ht]
  have h₁ : q.1 ≤ q.1+u := le_add_of_nonneg_right hu.le
  have hγ (t) (h : t ∈ Icc q.1 (q.1+u)) := (hg t ⟨h₀.trans h.1,h.2.trans hw'⟩).1
  have hh := hg _ ⟨h₀.trans h₁,hw'⟩
  have heq : v = (A p q).2 := flux_direction_eq (he hw)
  rw [heq]
  refine ⟨hi.mp hw,(hg q.1 ⟨h₀,hw.le⟩).1.2.1,γ (q.1+u),hh.1.1,?_,?_,?_⟩
  · simpa only [add_sub_cancel_left] using flux_flow_length (γ := γ) (W := W) h₁ hγ
  · simpa only [add_sub_cancel_left] using hh.2
  exact flux_short_chord (γ := γ) (W := W) (w := q.1) hs hsel hx hr rfl hu hub hur (left_mem_Icc.mpr h₁)
    (add_sub_cancel_left _ _) hγ (by change D S (A p q).1 (A p q).1 ≤ _; rw [intrinsicEDist_self hx.1]; exact bot_le)

theorem flux_direction_backward (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {x y : E3} (hx : x ∈ S ∩ V) (hy : y ∈ S ∩ V) (hr : 0 < fluxRadius S P d k x)
    {b u : ℝ} (hu : 0 < u) (hub : u = b*fluxRadius S P d k x)
    (hur : 3*u ≤ fluxRadius S P d k x / 4) (hxy : D S x y ≤ E u)
    (hn : y ∉ fluxInterface S (fluxRadius S P d k))
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {q : Q} (hq : q ∈ fluxParams S P d k p (A p)) (he : (A p q).1 = y) :
    let s := fluxRadius S P d k
    let v := fluxDirection S s y
    ‖v‖ = 1 ∧ ∃ z ∈ S, D S y z ≤ E u ∧
      s z = s y - u ∧ ‖y-z-u • v‖ ≤ 4*b*u := by
  subst y
  intro s v
  let γ := fun t => (A p (t,q.2)).1
  let W := fun t => (A p (t,q.2)).2
  obtain ⟨_,ht,hT,hi,he,hg⟩ := flux_direction_window hs hd hk hsel hp hq
  have hl := (hsel.2.2.2.2.2.2.2.1 _ hx _ hy).trans hxy
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff hu.le] at hl
  have h₀ : 0 ≤ q.1-u := by linarith only [(abs_le.mp hl).2,ht,hur,hu]
  have h₁ : q.1-u ≤ q.1 := sub_le_self _ hu.le
  have hγ (t) (h : t ∈ Icc (q.1-u) q.1) := (hg t ⟨h₀.trans h.1,h.2.trans hT⟩).1
  have hh := hg _ ⟨h₀,h₁.trans hT⟩
  have heq : v = (A p q).2 := flux_direction_eq (he (hi.mpr hn))
  rw [heq]
  have hd' := flux_flow_length (γ := γ) (W := W) h₁ hγ
  rw [sub_sub_cancel,intrinsicEDist_comm] at hd'
  refine ⟨(hg q.1 ⟨h₀.trans h₁,hT⟩).1.2.1,γ (q.1-u),hh.1.1,hd',?_,?_⟩
  · rw [show (q.1-u)-q.1 = -u by ring] at hh
    exact hh.2
  refine flux_short_chord (γ := γ) (W := W) (w := q.1) hs hsel hx hr rfl hu hub hur (right_mem_Icc.mpr h₁)
    (sub_sub_cancel _ _) hγ ?_
  refine (intrinsicEDist_triangle S x _ _).trans ((add_le_add hxy hd').trans ?_)
  rw [← ENNReal.ofReal_add hu.le hu.le,two_mul]

end RemovableSingularityLean.IntrinsicFlux
