/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCutInside
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnCut
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Tactic.Linarith

/-!
# Relative Lipschitz bounds for the return cutoff

§5. Work even at points outside the working window
if the envelope is finite and positive there. Finiteness and
the intrinsic Lipschitz bound persist on an entire neighborhood.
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

variable {Y : Set E3} {b : ℝ}

theorem flux_cut_near (hs : embedded_surface S) {p : E3} (hp : p ∈ S)
    (hb : b ∈ Ioc (0:ℝ) (1/8)) (hr : 0 < fluxRadius S P d k p) :
    let s := fluxRadius S P d k
    let χ := fluxTurnCut S Y s b
    ContinuousWithinAt s S p ∧ (∃ W ∈ 𝓝[S] p, LipschitzOnWith (80 / (b*s p)).toNNReal χ W) ∧
      ‖gapBaseGradient S χ p‖ ≤ 80 / (b*s p) := by
  intro s χ
  have he : fluxEnvelope S P d k p < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    simp [fluxRadius,h] at hr
  let W := {x | fluxEnvelope S P d k x < ⊤}
  have hw : W ∈ 𝓝[S] p := by
    filter_upwards [mass_intrinsic_near hs hp zero_lt_one] with x hx
    exact (flux_envelope_step S P d k x p).trans_lt
      (ENNReal.add_lt_top.mpr ⟨he,hx.trans ENNReal.ofReal_lt_top⟩)
  refine ⟨?_,flux_turn_cut hs hp hr hb.1 hb.2
    ⟨W,hw,fun _ hx _ hy => flux_radius_lipschitz hx hy⟩⟩
  refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t,_,ht,hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  filter_upwards [hw,mass_intrinsic_near hs hp (ENNReal.ofReal_pos.mp ht)] with x hx hx'
  rw [edist_comm]
  exact (flux_radius_lipschitz he hx).trans_lt (hx'.trans hlt)

theorem flux_cut_window (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ S ∩ V) (hb : b ∈ Ioc (0:ℝ) (1/8)) :
    0 < fluxRadius S P d k p ∧ b * fluxRadius S P d k p ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hr,_⟩ := hsel
  obtain ⟨hpos,hcap,_⟩ := (hr b ⟨hb.1,by linarith only [hb.2]⟩).2 p hp
  exact ⟨pos_of_mul_pos_right hpos hb.1.le,hcap⟩

end RemovableSingularityLean.IntrinsicFlux
