/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCore
public import RemovableSingularityLean.Weights.BandRaise
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Restricting the current weight to one annular test

§7. Only the closed support sees the physical weight.
Extend from this compact set for the Lipschitz tests. On the nonzero
set the extension has the same germ on the surface.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter LocalGeometry OneSidedCurvature
open scoped Topology NNReal

theorem band_moment_annulus_weight {S : Set E3} {R M : ℝ} {j : ℕ} {δ : ℕ → ℝ}
    {W c : E3 → ℝ} (hs : embedded_surface S)
    (hw : ∀ x ∈ countDomain S M δ j, 0 < W x)
    (hreg : bandRegular E3 S (countDomain S M δ j) W) :
    let U := countCore S M δ j
    let O := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let V := {y : E3 | R • y ∈ S} ∩ O
    proper_in V O → LocallyLipschitzOn V c →
    (∀ y ∈ V, (R • y ∉ U ∨ ‖y‖ < 1/32 ∨ 1/8 < ‖y‖) → c =ᶠ[𝓝[V] y] fun _ => 0) →
    let K := closure {z ∈ V | c z ≠ 0}
    IsCompact K ∧ K ⊆ V ∧ (∀ y ∈ K, R • y ∈ U ∧ 1/32 ≤ ‖y‖ ∧ ‖y‖ ≤ 1/8) ∧
    ∃ w : E3 → ℝ, LocallyLipschitzOn V w ∧
      (∀ y ∈ closure {z ∈ V | c z ≠ 0}, 0 < w y) ∧
      (∀ y ∈ V, c y ≠ 0 ∨ gapBaseGradient V c y ≠ 0 →
        y ∈ K ∧ w y = W (R • y)) ∧
      ∀ y ∈ V, c y ≠ 0 → w =ᶠ[𝓝[V] y] fun z => W (R • z) := by
  intro U O V hp hc hz K
  let D := {z ∈ V | c z ≠ 0}
  have hn (y) (he : c =ᶠ[𝓝[V] y] fun _ => 0) : y ∉ K := by
    intro h
    have := mem_closure_iff_nhdsWithin_neBot.mp h
    have ht : ∀ᶠ z in 𝓝[D] y, c z = 0 :=
      he.filter_mono (nhdsWithin_mono _ (show D ⊆ V from fun _ h => h.1))
    obtain ⟨z,hz',hz''⟩ := (ht.and (show ∀ᶠ z in 𝓝[D] y, z ∈ D from self_mem_nhdsWithin)).exists
    exact hz''.2 hz'
  have hb : K ⊆ {y : E3 | 1/32 ≤ ‖y‖ ∧ ‖y‖ ≤ 1/8} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    intro y hy
    exact ⟨le_of_not_gt fun h => hy.2 ((hz y hy.1 (.inr (.inl h))).self_of_nhdsWithin hy.1),
      le_of_not_gt fun h => hy.2 ((hz y hy.1 (.inr (.inr h))).self_of_nhdsWithin hy.1)⟩
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0:E3) (1/8)).of_isClosed_subset isClosed_closure ?_
    intro y hy
    simpa only [mem_closedBall,dist_zero_right] using (hb hy).2
  have hV : K ⊆ V := by
    intro y hy
    exact hp.2 ⟨closure_mono (show D ⊆ V from fun _ h => h.1) hy,
      by linarith only [(hb hy).1],by linarith only [(hb hy).2]⟩
  have hU (y) (hy : y ∈ K) : R • y ∈ U := by
    by_contra h
    exact hn y (hz y (hV hy) (.inl h)) hy
  let d : E3 →L[ℝ] E3 := R • ContinuousLinearMap.id ℝ E3
  have hl : LocallyLipschitzOn K (W ∘ d) := by
    intro y hy
    have hx := hU y hy
    obtain ⟨p,hpx,hc',hm,he,_⟩ := band_retract hs hx.1.1 hx.1.2.1
    have hu := count_core_subset S M δ j hx
    obtain ⟨L,T,hT,hL⟩ := (hreg p _ hc' hm (by rwa [hpx])).exists_lipschitzOnWith
    have ht : Tendsto d (𝓝[K] y) (𝓝[S] (d y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨d.continuous.continuousWithinAt,
        Filter.Eventually.mono self_mem_nhdsWithin fun _ h => (hV h).1⟩
    let A := d ⁻¹' T ∩ {z | p (d z) = d z}
    have ha : A ∈ 𝓝[K] y :=
      inter_mem (ht (mem_nhdsWithin_of_mem_nhds hT)) (ht.eventually he)
    have h' := hL.comp (d.lipschitzWith.lipschitzOnWith (s := A)) (fun _ h => h.1)
    refine ⟨L * ‖d‖₊,A,ha,?_⟩
    intro z hz' z' hz''
    simpa only [Function.comp_apply,show p (d z) = d z from hz'.2,
      show p (d z') = d z' from hz''.2] using h' hz' hz''
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hK
  obtain ⟨w,hw',he⟩ := hL.extend_real
  refine ⟨hK,hV,fun y hy => ⟨hU y hy,hb hy⟩,w,hw'.locallyLipschitz.locallyLipschitzOn,?_,?_,?_⟩
  · intro y hy
    rw [← he hy]
    exact hw _ (count_core_subset S M δ j (hU y hy))
  · intro y hy h
    have hy' : y ∈ K := by
      by_contra h'
      have ht : c =ᶠ[𝓝[V] y] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          (isClosed_closure.isOpen_compl.mem_nhds h')] with z hz' hz''
        exact Classical.byContradiction fun h => hz'' (subset_closure (show z ∈ D from ⟨hz',h⟩))
      apply h.elim (fun h => h (ht.self_of_nhdsWithin hy))
      intro h'
      apply h'
      simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,ht.fderivWithin_eq_of_mem hy,
        fderivWithin_const_apply,map_zero,inner_zero_right,zero_smul,sub_zero]
    exact ⟨hy',(he hy').symm⟩
  intro y hy hy'
  filter_upwards [self_mem_nhdsWithin,(hc.continuousOn y hy).eventually
    (eventually_ne_nhds hy')] with z hz' hz''
  exact (he (subset_closure (show z ∈ D from ⟨hz',hz''⟩))).symm

end RemovableSingularityLean.Weights
