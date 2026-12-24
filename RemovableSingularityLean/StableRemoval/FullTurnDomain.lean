/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnHit
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A common open domain for the terminal projection

§7. Use the relative interior of the
endpoint conditions, so the terminal disk is specified by the
return at each point. The good points in the support belong to
this domain. Uniform width for the cutoff is a separate estimate.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped Real RealInnerProductSpace

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "T" => (2 * π)

variable {S k : Set E3} {Φ : ℝ → E3 → E3} {N Y : E3 → E3} {x : E3} {l b ε : ℝ}

/-- The relative interior of the endpoint conditions. -/
@[expose] def fullTurnDomain (S : Set E3) (Y N : E3 → E3) (l b : ℝ) : Set E3 :=
  {x ∈ S | ∀ᶠ p in 𝓝[S] x, Y p ∈ S ∧ ‖Y p‖ = ‖p‖ ∧ ‖p‖ ≤ 1/4 ∧
    l ≤ relativeCurvatureRadius S p ∧ l ≤ relativeCurvatureRadius S (Y p) ∧
    dist p (Y p) ≤ b*(l*‖p‖) ∧ ‖N p - N (Y p)‖ ≤ b}

theorem full_turn_domain_open (hx : x ∈ fullTurnDomain S Y N l b) :
    fullTurnDomain S Y N l b ∈ 𝓝[S] x := by
  filter_upwards [self_mem_nhdsWithin,eventually_eventually_nhdsWithin.mpr hx.2]
    with p hp h using ⟨hp,h⟩

theorem full_turn_domain_end (hx : x ∈ fullTurnDomain S Y N l b) :
    Y x ∈ S ∧ ‖Y x‖ = ‖x‖ ∧ ‖Y x‖ ≤ 1/4 ∧
    l ≤ relativeCurvatureRadius S x ∧ l ≤ relativeCurvatureRadius S (Y x) ∧
    dist x (Y x) ≤ b*(l*‖Y x‖) ∧ ‖N x - N (Y x)‖ ≤ b := by
  obtain ⟨hy,he,hr,hx',hy',hd,hn⟩ := hx.2.self_of_nhdsWithin hx.1
  exact ⟨hy,he,he.trans_le hr,hx',hy',by rwa [he],hn⟩

private theorem full_turn_domain_mem (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hY : Continuous Y) (hx : x ∈ S)
    (hm : ∀ᶠ p in 𝓝[S] x, Y p ∈ S ∧ ‖Y p‖ = ‖p‖)
    (hr : ‖x‖ < 1/4) (hx' : l < relativeCurvatureRadius S x)
    (hy' : l < relativeCurvatureRadius S (Y x))
    (hd : dist x (Y x) < b*(l*‖x‖)) (hN : ‖N x - N (Y x)‖ < b) :
    x ∈ fullTurnDomain S Y N l b := by
  have ht : Tendsto Y (𝓝[S] x) (𝓝[S] (Y x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hY.continuousWithinAt,hm.mono fun _ h => h.1⟩
  have hy := (hm.self_of_nhdsWithin hx).1
  have hd' : ∀ᶠ p in 𝓝[S] x, dist p (Y p) < b*(l*‖p‖) :=
    (continuous_id.dist hY).continuousWithinAt.tendsto.eventually_lt
      (continuous_const.mul (continuous_const.mul continuous_norm)).continuousWithinAt.tendsto hd
  have hN' : ∀ᶠ p in 𝓝[S] x, ‖N p - N (Y p)‖ < b :=
    ((hc x hx).tendsto.sub ((hc _ hy).tendsto.comp ht)).norm.eventually (gt_mem_nhds hN)
  refine ⟨hx,?_⟩
  filter_upwards [hm,continuousWithinAt_id.norm.eventually (gt_mem_nhds hr),
    (initial_radius_continuous hs hp x hx).eventually (lt_mem_nhds hx'),
    ((initial_radius_continuous hs hp _ hy).tendsto.comp ht).eventually (lt_mem_nhds hy'),
    hd',hN'] with p hm' hr' hu hv h₁ h₂
  exact ⟨hm'.1,hm'.2,hr'.le,hu.le,hv.le,h₁.le,h₂.le⟩

/-- The good-set threshold is twice the radius used on the open
domain. Only interior points of the flow band are needed here. -/
theorem full_turn_good_end (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ p ∈ S, euclideanUnitNormal S p (N p))
    (hks : k ⊆ S) (hφ : Continuous (Function.uncurry Φ)) (h0 : Φ 0 = id)
    (hm : ∀ p ∈ k, ∀ t, Φ t p ∈ k ∧ ‖Φ t p‖ = ‖p‖ ∧
      HasDerivAt (fun s => Φ s p) (tubeCross (N (Φ t p)) (Φ t p)) t)
    (hl : 0 < l) (hε : 6*ε ≤ b*(l/2)) (hε' : ε ≤ b)
    (hx : x ∈ fullTurnGood S k Φ T l ε) (hk : k ∈ 𝓝[S] x) (hr : ‖x‖ < 1/4) :
    x ∈ fullTurnDomain S (Φ T) N (l/2) b ∧
      dist x (Φ T x) ≤ 6*‖x‖*fullTurnCost S Φ T x ∧
      ‖N x - N (Φ T x)‖ ≤ fullTurnCost S Φ T x := by
  have hx' := hks hx.1
  have hr' : 0 < ‖x‖ := norm_pos_iff.mpr (hp.1 hx').2
  have hT : 0 ≤ T := mul_nonneg zero_le_two Real.pi_pos.le
  have hdy := hx.2.2 T (right_mem_Icc.mpr hT)
  have hdx := hx.2.2 0 (left_mem_Icc.mpr hT)
  rw [h0,id_eq] at hdx
  obtain ⟨_,_,_,_,hN,hd⟩ := full_turn_orbit (X := fun t => Φ t x) hs hc hn
    (hφ.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun s _ => hks (hm x hx.1 s).1) (fun s _ => (hm x hx.1 s).2.2)
  simp only [h0,id_eq] at hN hd
  rw [norm_sub_rev] at hN
  rw [norm_sub_rev,← dist_eq_norm] at hd
  refine ⟨full_turn_domain_mem hs hp hc
    (hφ.comp (continuous_const.prodMk continuous_id)) hx' ?_ hr
    ((half_lt_self hl).trans_le hdx) ((half_lt_self hl).trans_le hdy) ?_
    (hN.trans_lt (hx.2.1.trans_le hε')),hd,hN⟩
  · filter_upwards [hk] with p h using ⟨hks (hm p h T).1,(hm p h T).2.1⟩
  refine hd.trans_lt ?_
  change 6*‖x‖*fullTurnCost S Φ T x < _
  linarith only [mul_lt_mul_of_pos_right hx.2.1 hr',mul_le_mul_of_nonneg_right hε hr'.le]

end RemovableSingularityLean.StableRemoval
