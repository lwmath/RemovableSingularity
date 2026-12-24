/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAdjustedRadius
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusSize
import RemovableSingularityLean.IntrinsicFlux.FluxGradient
import RemovableSingularityLean.IntrinsicFlux.FluxTurnCurvature
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform comparison of the two radii

§5. At a tie any chosen incoming direction has
unit length and is tangent. At a center the cutoff removes all
dependence on the choice. This comparison therefore holds on the
entire working part of the surface.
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

local notation "U" => ball (0 : E3) 1

private theorem flux_chosen_direction {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T) {x : E3} (hx : x ∈ S ∩ V) (hne : x ∉ P) :
    let e := fluxDirection S (fluxRadius S P d k) x
    ‖e‖ = 1 ∧ e ∈ tangentConeAt ℝ S x := by
  intro e
  obtain ⟨C,_,_,_,ha,hmin⟩ := hsel.2.2.2.2.2.2.2.2.1 x hx hne
  obtain ⟨u,hu,he⟩ := (hmin.self_of_nhdsWithin hx.1).1
  obtain ⟨p,hp,harr⟩ := ha u hu
  have hi := flux_arrival_incoming hs hd hk hp (hsel.2.1 hp).1
    (harr.self_of_nhdsWithin hx.1) he
  have hv : e ∈ fluxIncoming S (fluxRadius S P d k) x := Classical.epsilon_spec ⟨_,hi⟩
  obtain ⟨γ,Y,hx',he',hγ,_⟩ := hv
  rw [← he']
  exact ⟨hγ.self_of_nhds.2.1,flux_tangent hs ⟨γ,0,hx',hγ.self_of_nhds.2.2.1,
    hγ.mono fun _ h => h.1⟩⟩

theorem flux_adjusted_comparable {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ B : ℝ, 0 < B ∧ ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    let G := fun y : E3 => F (c + τ • y)
    ∀ {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ},
      embedded_surface S → 0 < d → 0 < k → K ⊆ ball (0:E3) (1/4) →
      FluxTurnSelection S V K H d k P A T → ∀ x ∈ S ∩ V,
      let s := fluxRadius S P d k x
      let r := fluxAdjustedRadius G S P d k x
      0 < r ∧ s / B ≤ r ∧ r ≤ s * B := by
  obtain ⟨M,hM,hsize⟩ := flux_radius_size hl hb hh hf hell
  refine ⟨Real.exp M,Real.exp_pos _,?_⟩
  intro c τ hτ G S V K P H d k A T hs hd hk hK hsel x hx s r
  let e := fluxDirection S (fluxRadius S P d k) x
  let b := fluxCoreWeight S P d k x * fluxIntrinsicRatio G S x e
  have hpos : 0 < s := ((flux_turn_curvature hs hsel).2.1 x hx).1
  have hb' : |b| ≤ M := by
    by_cases h : x ∈ P
    · have hdist : intrinsicEDist S x x ≤ E (k * cappedRadius S d x / 20) :=
        (intrinsicEDist_self hx.1).trans_le bot_le
      have hw := (flux_core_weight_local hs hd hk hsel hx.1 h hdist).self_of_nhdsWithin hx.1
      unfold b
      rw [hw,intrinsicEDist_self hx.1,ENNReal.toReal_zero,zero_div,
        flux_radius_cut.2.2.1 0 (by norm_num),zero_mul,abs_zero]
      exact hM.le
    obtain ⟨he,ht⟩ := flux_chosen_direction hs hd hk hsel hx h
    obtain ⟨hl₀,_,_,_,hsub,_⟩ :=
      (hsel.2.2.2.2.2.2.2.2.2.1 (1/4) ⟨by norm_num,le_rfl⟩).2 x hx
    have hxK : x ∈ S ∩ K := hsub (subset_closure ⟨hx.1,(intrinsicEDist_self hx.1).trans_lt
      (ENNReal.ofReal_pos.mpr hl₀)⟩)
    have hx' : x ∈ closedBall (0:E3) (1/2) := mem_closedBall.mpr
      ((mem_ball.mp (hK hxK.2)).le.trans (by norm_num))
    have hw := flux_core_weight_bounds S P d k x
    unfold b
    rw [abs_mul,abs_of_nonneg hw.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans (hsize c τ hτ hs hx.1 hx' he ht).1
  change 0 < s * Real.exp b ∧ s / Real.exp M ≤ s * Real.exp b ∧ s * Real.exp b ≤ s * Real.exp M
  rw [div_eq_mul_inv,← Real.exp_neg]
  exact ⟨mul_pos hpos (Real.exp_pos _),mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (abs_le.mp hb').1) hpos.le,mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (abs_le.mp hb').2) hpos.le⟩
end RemovableSingularityLean.IntrinsicFlux
