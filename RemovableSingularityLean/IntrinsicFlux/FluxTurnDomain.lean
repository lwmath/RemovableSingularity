/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnEnds
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The union of starting balls

§5. Choose the domain using intrinsic balls so that
different nearby sheets are kept separate. Both the center and
the endpoint are within the displayed bounds of any base point.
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


variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {Y : Set E3} {ν : E3 → E3} {F : ℝ → E3 → E3 → Prop} {D₁ : E3 → ℝ≥0∞}
    {δ c b : ℝ}

/-- Base domain for the full-turn normal displacement. -/
@[expose] def fluxTurnDomain (S Y : Set E3) (s : E3 → ℝ) (b : ℝ) : Set E3 :=
  {p ∈ S | ∃ x ∈ Y, D S x p < E (b*s x)}

theorem flux_turn_domain_open {s : E3 → ℝ} (hs : embedded_surface S)
    {p : E3} (hp : p ∈ fluxTurnDomain S Y s b) : fluxTurnDomain S Y s b ∈ 𝓝[S] p := by
  obtain ⟨hp,x,hx,h⟩ := hp
  filter_upwards [self_mem_nhdsWithin,
    (mass_distance_continuous hs x p hp).eventually (gt_mem_nhds h)] with z hz h'
  exact ⟨hz,x,hx,h'⟩

theorem flux_turn_domain_mem {s : E3 → ℝ} (hY : FluxTurnEnds S V Y ν s F D₁ δ c)
    (hb : 0 < b) : Y ⊆ fluxTurnDomain S Y s b := by
  intro x hx
  obtain ⟨hx',_,_,hr,_⟩ := hY.1 x hx
  exact ⟨hx'.1,x,hx,(intrinsicEDist_self hx'.1).trans_lt (ENNReal.ofReal_pos.mpr (mul_pos hb hr))⟩

theorem flux_base_close (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc (0:ℝ) (1/8)) (hsmall : 3*b ≤ δ)
    {x p : E3} (hx : x ∈ Y) (hp : D S x p < E (b * fluxRadius S P d k x)) :
    let r := fluxRadius S P d k x
    let y := fluxShiftPoint F (2*π*r,x)
    D S x p ≤ E (δ*r) ∧ dist p y ≤ 4*δ*r ∧ ‖ν x - ν y‖ ≤ δ := by
  intro r y
  obtain ⟨_,_,_,hr,_,hD,hpos,hn,_⟩ := hY.1 x hx
  have hb' : b ≤ δ := by linarith only [hb.1,hsmall]
  have h := hp.le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb' hr.le))
  have hd := (edist_le_intrinsicEDist _ _ _).trans h
  rw [edist_dist,dist_comm, ENNReal.ofReal_le_ofReal_iff (mul_pos hδ.1 hr).le] at hd
  have ht := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hD.le).trans_eq
    (ENNReal.toReal_ofReal hδ.1.le)
  refine ⟨h,?_,by rw [norm_sub_rev]; exact hn.trans ht⟩
  have hd' : dist x y ≤ 3*r*δ := by
    rw [dist_comm]
    exact hpos.trans (mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) hr.le))
  exact (dist_triangle p x y).trans ((add_le_add hd hd').trans_eq (by unfold r; ring))

end RemovableSingularityLean.IntrinsicFlux
