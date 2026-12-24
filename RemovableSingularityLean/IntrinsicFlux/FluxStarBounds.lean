/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnCurvature
public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalBall
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-!
# Curvature supremum as a measurable shift weight

§5. The ball of radius one quarter of the shifted
distance gives a bound uniform in the smaller scale. A witness
for a strict lower bound stays in the moving open ball locally.
Only the interior of the working region is used for the weight.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "D" => intrinsicEDist

variable {S V K P : Set E3} {H d k u : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

private theorem flux_star_bdd (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T) (hu : u ∈ Ioc (0:ℝ) (1/4))
    {y : E3} (hy : y ∈ S ∩ V) :
    BddAbove (gapBaseCurvature S '' {z ∈ S | D S y z < E (u * fluxRadius S P d k y)}) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hrad,_⟩ := hsel
  obtain ⟨_,_,_,hk,hsub,_⟩ := (hrad u hu).2 y hy
  exact (hk.bddAbove_image ((continuousOn_gapBaseCurvature hs).mono
    (hsub.trans inter_subset_left))).mono (image_mono subset_closure)

theorem flux_star_bounds (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T) (hu : u ∈ Ioc (0:ℝ) (1/4))
    {y : E3} (hy : y ∈ S ∩ V) :
    let s := fluxRadius S P d k
    0 ≤ fluxCurvatureStar S s u y ∧ s y * fluxCurvatureStar S s u y ≤ 8 := by
  intro s
  have hpos := ((flux_turn_curvature hs hsel).2.1 y hy).1
  have hbound := flux_star_bdd hs hsel hu hy
  obtain ⟨_,_,_,_,_,_,_,_,_,hrad,_⟩ := hsel
  obtain ⟨_,_,_,_,_,hA,_⟩ := (hrad (1/4) ⟨by norm_num,le_rfl⟩).2 y hy
  have hmem : y ∈ {z ∈ S | D S y z < E (u * s y)} :=
    ⟨hy.1,(intrinsicEDist_self hy.1).trans_lt (ENNReal.ofReal_pos.mpr (mul_pos hu.1 hpos))⟩
  have hne := mem_image_of_mem (gapBaseCurvature S) hmem
  constructor
  · exact (gapBaseCurvature_nonneg S y).trans (le_csSup hbound hne)
  apply (le_div_iff₀' hpos).mp
  refine csSup_le ⟨_,hne⟩ ?_
  rintro _ ⟨z,hz,rfl⟩
  have hh : 1/4 * s y * gapBaseCurvature S z ≤ 1 :=
    hA _ hz.1 (hz.2.le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu.2 hpos.le)))
  exact (le_div_iff₀' hpos).mpr (by linarith only [hh])

theorem flux_star_cut (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T) (hu : u ∈ Ioc (0:ℝ) (1/4)) :
    let s := fluxRadius S P d k
    let h := (S ∩ interior V).indicator (fun x => E (fluxCurvatureStar S s u x))
    Measurable h ∧ ∀ x ∈ S, h x ≤ E 8 / E (s x) := by
  intro s h
  let W := S ∩ interior V
  have hsub : W ⊆ S ∩ V := inter_subset_inter_right _ interior_subset
  have hm : MeasurableSet W := (measurableSet_gap_surface hs).inter isOpen_interior.measurableSet
  have hpos (x) (hx : x ∈ W) : 0 < s x := ((flux_turn_curvature hs hsel).2.1 _ (hsub hx)).1
  have hs' : ContinuousOn s W := by
    obtain ⟨_,_,_,_,_,_,_,hlip,_⟩ := hsel
    intro x hx
    have hc := (mass_distance_continuous hs x x hx.1).mono (show W ⊆ S from inter_subset_left)
    refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
    have he : D S x x < ε := (intrinsicEDist_self hx.1).trans_lt hε
    filter_upwards [self_mem_nhdsWithin,hc.eventually (gt_mem_nhds he)] with z hz hd
    rw [edist_comm]
    exact (hlip x (hsub hx) z (hsub hz)).trans_lt hd
  have hr : ContinuousOn (fun x => E (u * s x)) W :=
    ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hs')
  have hlsc : LowerSemicontinuousOn (fluxCurvatureStar S s u) W := by
    intro x hx c hc
    let B := {z ∈ S | D S x z < E (u * s x)}
    have hxB : x ∈ B := ⟨hx.1,(intrinsicEDist_self hx.1).trans_lt
      (ENNReal.ofReal_pos.mpr (mul_pos hu.1 (hpos _ hx)))⟩
    have hne : (gapBaseCurvature S '' B).Nonempty := ⟨_,x,hxB,rfl⟩
    obtain ⟨_,⟨z,hz,rfl⟩,hcz⟩ := exists_lt_of_lt_csSup hne hc
    have hdist := (mass_distance_continuous hs z x hx.1).mono (show W ⊆ S from inter_subset_left)
    have hzx : D S z x < E (u * s x) := (intrinsicEDist_comm S z x).trans_lt hz.2
    filter_upwards [self_mem_nhdsWithin,hdist.eventually_lt (hr x hx) hzx] with y hy hzy
    exact hcz.trans_le (le_csSup (flux_star_bdd hs hsel hu (hsub hy))
      ⟨z,⟨hz.1,(intrinsicEDist_comm S y z).trans_lt hzy⟩,rfl⟩)
  constructor
  · refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
    · convert (lowerSemicontinuous_restrict_iff.mpr hlsc).measurable.ennreal_ofReal using 1
      exact funext fun x => indicator_of_mem x.property (fun z => E (fluxCurvatureStar S s u z))
    exact (show Wᶜ.domRestrict h = fun _ => 0 from
      funext fun x => indicator_of_notMem x.property (fun z => E (fluxCurvatureStar S s u z))).symm ▸ measurable_const
  intro x hx
  by_cases hv : x ∈ interior V
  · have hx' : x ∈ W := ⟨hx,hv⟩
    have hbound := (flux_star_bounds hs hsel hu (hsub hx')).2
    rw [show h x = E (fluxCurvatureStar S s u x) from indicator_of_mem hx' _,
      ← ENNReal.ofReal_div_of_pos (hpos _ hx')]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (hpos _ hx')).mpr hbound)
  simp [h,hv]

end RemovableSingularityLean.IntrinsicFlux
