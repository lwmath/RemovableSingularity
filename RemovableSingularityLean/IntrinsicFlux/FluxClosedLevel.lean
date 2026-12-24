/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCircleReach
import RemovableSingularityLean.IntrinsicFlux.FluxMargin
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import RemovableSingularityLean.OneSidedCurvature.MassDistances

/-!
# The radius is constant throughout a turn

§5. Every point on a closed arc lies in the
comparison region of its own fan. The radius is continuous there,
so the same level is maintained at each junction.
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

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}


theorem flux_closed_level {K : Set E3} {H : ℝ} (hs : embedded_surface S) (hd : 0 < d)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {r : ℝ} {i : ↥(fluxContributing S P V d k) × ℕ} (hl : 0 < L i r) :
    ∀ t ∈ Icc 0 (L i r), g i (r,t) ∈ S ∩ V ∧ fluxRadius S P d k (g i (r,t)) = r := by
  let p := i.1
  let l := k*cappedRadius S d p / 20
  let γ := fun t => g i (r,t)
  let s := fluxRadius S P d k
  obtain ⟨_,_,_,_,_,_,hb,hlip,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨_,z,hz,hbuf,he⟩ := p.property
  have hV := flux_margin hd hz hbuf (fun y hy => ⟨(hb y hy).1,(hb y hy).2.2.1⟩) he
  obtain ⟨_,_,δ,hδ,_,_,_,hA,h0,_⟩ := (hfan p p.property).1
  obtain ⟨_,hc,hi⟩ := ((ha.2 p).2 r).2.2.1 i.2
  obtain ⟨_,_,_,_,ht,hγ,h₀,h₁⟩ := hc hl
  have hrad {t θ : ℝ} (he : γ t = (A p (r-l,θ)).1) : γ t ∈ S ∩ V := by
    have hu (u) (h : u ∈ Icc 0 (r-l)) :=
      (hA u ⟨(neg_lt_zero.mpr hδ).trans_le h.1,h.2.trans_lt ht.2⟩ θ).1
    have hlen := mass_unit_distance ht.1.le hu
    rw [show (A p (0,θ)).1 = p from congrArg Prod.fst (h0 θ)] at hlen
    have hdist := (edist_le_intrinsicEDist _ _ _).trans hlen
    rw [edist_dist,dist_comm, ENNReal.ofReal_le_ofReal_iff ht.1.le] at hdist
    rw [he]
    exact ⟨(hu _ (right_mem_Icc.mpr ht.1.le)).1,hV (mem_closedBall.mpr (hdist.trans ht.2.le))⟩
  have hm : MapsTo γ (Icc 0 (L i r)) (S ∩ V) := by
    intro u hu
    rcases hu.1.eq_or_lt with h|h
    · rw [← h]
      exact hrad h₀
    rcases hu.2.eq_or_lt with h'|h'
    · rw [h']
      exact hrad h₁
    exact hrad (hi u ⟨h,h'⟩).2.1
  have hcont : ContinuousOn (s ∘ γ) (Icc 0 (L i r)) := by
    intro u hu
    have hD := (mass_distance_continuous hs (γ u)).comp hγ.continuousOn
      (hm.mono_right inter_subset_left) u hu
    refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
    have he := (intrinsicEDist_self (hm hu).1).trans_lt hε
    filter_upwards [self_mem_nhdsWithin,hD.eventually (gt_mem_nhds he)] with v hv hlt
    rw [edist_comm]
    exact (hlip _ (hm hu) _ (hm hv)).trans_lt hlt
  have hconst : EqOn (s ∘ γ) (fun _ => r) (Ioo 0 (L i r)) := fun u hu => (hi u hu).2.2.2.1
  exact fun _ h => ⟨hm h,hconst.of_subset_closure hcont continuousOn_const
    Ioo_subset_Icc_self (by rw [closure_Ioo hl.ne]) h⟩

theorem flux_reach_level {K : Set E3} {H : ℝ} (hs : embedded_surface S) (hd : 0 < d)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} {t : ℝ} {x y : E3} (h : FluxCircleReach L g B t x y) :
    y ∈ S ∩ V ∧ fluxRadius S P d k y = fluxRadius S P d k x := by
  obtain ⟨_,r,_,_,i,j,u,v,_,_,_,_,hu,hv,_,rfl,rfl⟩ := h
  have hx := flux_closed_level hs hd hsel ha (hu.1.trans hu.2) u (Ioo_subset_Icc_self hu)
  have hy := flux_closed_level hs hd hsel ha (hv.1.trans_le hv.2) v (Ioc_subset_Icc_self hv)
  exact ⟨hy.1,hy.2.trans hx.2.symm⟩

end RemovableSingularityLean.IntrinsicFlux
