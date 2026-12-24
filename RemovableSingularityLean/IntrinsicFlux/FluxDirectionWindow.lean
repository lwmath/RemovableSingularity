/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRetained
import RemovableSingularityLean.IntrinsicFlux.FluxCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Radial segments on either side of the starting time

§5. Read the actual direction and the shifted
distance on the minimizing segment. A retained point has at least
half its radius available ahead. A neighbor needs only the length
available behind it.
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

theorem flux_direction_window (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {q : Q} (hq : q ∈ fluxParams S P d k p (A p)) :
    let s := fluxRadius S P d k
    let x := (A p q).1
    let γ := fun t => (A p (t,q.2)).1
    let W := fun t => (A p (t,q.2)).2
    0 < s x ∧ s x / 2 ≤ q.1 ∧ q.1 ≤ T p q.2 ∧
      (q.1 < T p q.2 ↔ x ∉ fluxInterface S s) ∧
      (q.1 < T p q.2 → fluxIncoming S s x = {W q.1}) ∧
      ∀ t ∈ Icc 0 (T p q.2), MassUnitAt S γ W t ∧ s (γ t) = s x + (t-q.1) := by
  intro s x γ W
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨⟨_,_,δ,hδ,_,_,_,hA,_⟩,_,_,_,hstop⟩ := hfan p hp
  obtain ⟨hT,hrad,hend,hint,_⟩ := hstop q.2 hq.1.2
  have hl : 0 < k * R S d p / 20 :=
    div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num)
  have he : s x = k * R S d p / 20 + q.1 := hq.2
  have hv := hq.1.1.1
  have ht := hl.trans hv
  have hqT := (hrad q.1 ⟨ht.le,hq.1.1.2⟩).mp he
  refine ⟨he.symm ▸ add_pos hl ht, by linarith only [hv,he],hqT,⟨fun h =>
    (hint q.1 ⟨ht,h⟩).1,fun hn => hqT.lt_of_ne ?_⟩,fun h =>
    (hint q.1 ⟨ht,h⟩).2,fun t h => ⟨(hA t
    ⟨(neg_lt_zero.mpr hδ).trans_le h.1,h.2.trans_lt hT.2⟩ q.2).1,?_⟩⟩
  · intro hh
    apply hn
    change (A p (q.1,q.2)).1 ∈ _
    rwa [hh]
  · have hh : s (γ t) = _ := (hrad t ⟨h.1,h.2.trans_lt hT.2⟩).mpr h.2
    linarith only [he,hh]

theorem flux_direction_neighbor (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {x y : E3} (hx : x ∈ fluxRetained S P V d k A T) (hy : y ∈ S)
    (hm : closedBall x (6*d) ⊆ V) (hxy : D S x y ≤ E (fluxRadius S P d k x / 4)) :
    ∃ p ∈ fluxContributing S P V d k, ∃ q ∈ fluxParams S P d k p (A p), (A p q).1 = y := by
  obtain ⟨hf,_,_,_,_,_,hb,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  have hΩ := flux_retained_exterior hx.2 hy hk hxy
  have hxV := hm (mem_closedBall_self (by positivity))
  have hr := (hb x ⟨hx.2.1,hxV⟩).2.2.2.2
  have he := (edist_le_intrinsicEDist _ _ _).trans hxy
  rw [edist_dist,dist_comm, ENNReal.ofReal_le_ofReal_iff
    (div_nonneg (show 0 ≤ fluxRadius S P d k x from ENNReal.toReal_nonneg) (by norm_num))] at he
  have hyV : closedBall y (13/4*d) ⊆ V := by
    intro z hz
    refine hm (mem_closedBall.mpr ((dist_triangle z y x).trans ?_))
    linarith only [mem_closedBall.mp hz,he,hr,hd]
  obtain ⟨p,hp,q,hq,heq⟩ := mem_iUnion₂.mp (flux_cover (A := A) hf hd hk
    (fun z hz => ⟨(hb z hz).1,(hb z hz).2.2.2.2⟩)
    (fun p hp => (hfan p hp).2.1) hΩ hyV)
  exact ⟨p,hp,q,hq,heq⟩

end RemovableSingularityLean.IntrinsicFlux
