/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Localization
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Stability from approximate tests on enlarged windows

§1 and §3. Enlarging the window changes the energy by a constant.
For each fixed vector field all realizations of the energy agree near
time zero, so the second derivative is independent of the error tolerance.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set Bundle Filter Topology
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
    [MeasurableSpace N] [BorelSpace N]
    {G : (x : N) → TangentSpace I₃ x → ℝ}

/-- It suffices to bound the second variation below by every negative
number on windows containing a fixed relatively compact open set. -/
theorem white_stable_window {S Ω U : Set N} (hG : elliptic_integrand G)
    (hu : IsOpen U) (hc : IsCompact (closure U)) (hsub : closure U ⊆ Ω)
    (h : ∀ X : (x : N) → TangentSpace I₃ x,
      ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)) →
      ∀ W : Set N, IsOpen W → IsCompact (closure W) → closure W ⊆ Ω →
        closure {x | X x ≠ 0} ⊆ W → U ⊆ W → ∀ ε : ℝ, 0 < ε →
        ∃ (δ : ℝ) (Φ : ℝ → N → N) (e : ℝ → ℝ), 0 < δ ∧ Φ 0 = id ∧
          (∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-δ) δ)) ∧
          (∀ t ∈ Ioo (-δ) δ, has_energy G (Φ t '' S) W (e t)) ∧
          ∃ (d : ℝ → ℝ) (a : ℝ), -ε ≤ a ∧
            (∀ᶠ t in 𝓝 0, HasDerivAt e (d t) t) ∧ HasDerivAt d a 0) :
    stable G S Ω := by
  have htest (ε : ℝ) (hε : 0 < ε) : variation_test G S Ω
      (fun e => ∃ (d : ℝ → ℝ) (a : ℝ), -ε ≤ a ∧
        (∀ᶠ t in 𝓝 0, HasDerivAt e (d t) t) ∧ HasDerivAt d a 0) := by
    intro X hX W ho hcompact hw hs
    have hcup : IsCompact (closure (W ∪ U)) := by
      rw [closure_union]
      exact hcompact.union hc
    have hΩ : closure (W ∪ U) ⊆ Ω := by
      rw [closure_union]
      exact union_subset hw hsub
    have hs' := hs.trans (subset_union_left (t := U))
    obtain ⟨δ, Φ, e, hδ, hΦ, hf, he, d, a, ha, hd, hd'⟩ :=
      h X hX (W ∪ U) (ho.union hu) hcup hΩ hs' subset_union_right ε hε
    have hinit := he 0 ⟨neg_lt_zero.mpr hδ, hδ⟩
    rw [hΦ, image_id] at hinit
    obtain ⟨b, _, hb, _, _⟩ := hinit.split ho.measurableSet
    rw [inter_eq_self_of_subset_right subset_union_left] at hb
    refine ⟨δ, Φ, fun t => e t - e 0 + b, hδ, hΦ, hf, ?_, d, a, ha,
      hd.mono (fun _ ht => (ht.sub_const _).add_const _), hd'⟩
    intro t ht
    obtain ⟨c, _, hc', _, _⟩ := (he t ht).split ho.measurableSet
    rw [inter_eq_self_of_subset_right subset_union_left] at hc'
    have heq := variation_energy_increment hG hX hΦ hf ht (ho.union hu).measurableSet
      ho.measurableSet hs' hs hinit hb (he t ht) hc'
    change has_energy G (Φ t '' S) W (e t - e 0 + b)
    rwa [heq, sub_add_cancel]
  intro X hX W ho hcompact hw hs
  obtain ⟨δ, Φ, e, hδ, hΦ, hf, he, d, a, _, hd, hd'⟩ :=
    htest 1 one_pos X hX W ho hcompact hw hs
  refine ⟨δ, Φ, e, hδ, hΦ, hf, he, d, a, ?_, hd, hd'⟩
  have he₀ : ∀ᶠ t in 𝓝 0, has_energy G (Φ t '' S) W (e t) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
    exact he t ht
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  obtain ⟨e', heq, d', a', ha', hk, hk'⟩ :=
    (htest (-c) (neg_pos.mpr hc)).energy_germ hG hX ho hcompact hw hs hδ hΦ hf he₀
  have hde : d =ᶠ[𝓝 0] d' := by
    filter_upwards [hd, hk, heq.eventuallyEq_nhds] with t ht ht' he'
    exact ht.unique (ht'.congr_of_eventuallyEq he')
  rw [hd'.unique (hk'.congr_of_eventuallyEq hde)]
  rwa [neg_neg] at ha'

end RemovableSingularityLean.RemovalCriteria
