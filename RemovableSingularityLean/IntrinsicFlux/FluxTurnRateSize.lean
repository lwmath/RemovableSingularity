/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnRate
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnErrorBound
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnCurvature
import Mathlib.Tactic.Linarith

/-!
# Pointwise control of the continuous rate on the exterior cells

§5. The Jacobi estimate controls the
radial error and the curvature radius controls the second
fundamental form.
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

theorem flux_turn_rate_size {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G) :
    let s := fluxRadius S P d k
    let h := (fluxTurnInterior S P V d k A).indicator (fluxTurnRate S s)
    ∀ x, h x ≤ E 14 / E (s x) := by
  intro s h x
  by_cases hx : x ∈ fluxTurnInterior S P V d k A
  case neg =>
    unfold h
    rw [indicator_of_notMem hx]
    exact bot_le
  unfold h
  rw [indicator_of_mem hx]
  obtain ⟨p,q,hq,rfl⟩ := mem_iUnion.mp hx
  have ht := flux_turn_error_bound hs hproper ho hd hd' hk hK hsel hG hsmall hGauss p.property
  have ha := (flux_turn_curvature hs hsel).2.1
  let l := k * cappedRadius S d p / 20
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd
    (hsel.2.1 p.property.1).1)) (by norm_num)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  have hθ : q.2 ∈ Ioc (-π) π := hq.1.1.2
  obtain ⟨hT,hr,_⟩ := (hfan p p.property).2.2.2.2 q.2 hθ
  have hq' : q.1 ∈ Ioo l (T p q.2) := by
    rw [← (flux_params_slice hθ hT.2 hl hr).2]
    exact hq
  obtain ⟨hx',hu⟩ := ht q.2 hθ q.1 hq'
  obtain ⟨hpos,hb⟩ := ha _ hx'
  rw [← ENNReal.ofReal_div_of_pos hpos]
  apply ENNReal.ofReal_le_ofReal
  have hk' : gapBaseCurvature S (A p q).1 ≤ 8 / s (A p q).1 := by
    refine (le_div_iff₀ hpos).mpr ?_
    linarith only [hpos,hb]
  exact (add_le_add hu hk').trans_eq (by rw [← add_div]; norm_num)

end RemovableSingularityLean.IntrinsicFlux
