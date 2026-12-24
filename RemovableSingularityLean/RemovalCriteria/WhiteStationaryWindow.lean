/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Localization
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Enlarging the stationarity window around the puncture

§3. Adjoin a fixed relatively compact open neighborhood
to the test window. The flow fixes the surface as a germ outside the
original window, so the added energy is constant in time.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set Bundle
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
    [MeasurableSpace N] [BorelSpace N]
    {G : (x : N) → TangentSpace I₃ x → ℝ}

/-- It suffices to test stationarity on windows containing a fixed
relatively compact open set whose closure lies in the ambient domain. -/
theorem white_stationary_window {S Ω U : Set N} (hG : elliptic_integrand G)
    (hu : IsOpen U) (hc : IsCompact (closure U)) (hsub : closure U ⊆ Ω)
    (h : ∀ X : (x : N) → TangentSpace I₃ x,
      ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)) →
      ∀ W : Set N, IsOpen W → IsCompact (closure W) → closure W ⊆ Ω →
        closure {x | X x ≠ 0} ⊆ W → U ⊆ W →
        ∃ (ε : ℝ) (Φ : ℝ → N → N) (e : ℝ → ℝ), 0 < ε ∧ Φ 0 = id ∧
          (∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε)) ∧
          (∀ t ∈ Ioo (-ε) ε, has_energy G (Φ t '' S) W (e t)) ∧ HasDerivAt e 0 0) :
    stationary G S Ω := by
  intro X hX W ho hcompact hw hs
  have hcup : IsCompact (closure (W ∪ U)) := by
    rw [closure_union]
    exact hcompact.union hc
  have hΩ : closure (W ∪ U) ⊆ Ω := by
    rw [closure_union]
    exact union_subset hw hsub
  obtain ⟨ε, Φ, e, hε, hΦ, hf, he, hd⟩ :=
    h X hX (W ∪ U) (ho.union hu) hcup hΩ (hs.trans subset_union_left) subset_union_right
  have hinit := he 0 ⟨neg_lt_zero.mpr hε, hε⟩
  rw [hΦ, image_id] at hinit
  obtain ⟨_, a, _, ha, _⟩ := hinit.split ho.measurableSet
  refine ⟨ε, Φ, fun t => e t - a, hε, hΦ, hf, ?_, hd.sub_const a⟩
  intro t ht
  obtain ⟨b, c, hb, hc', hsum⟩ := (he t ht).split ho.measurableSet
  have hext : c = a := (hc'.congr_surface
    (fun _ hx => variation_flow_germ hX hΦ hf ht (fun h => hx.2 (hs h)))).unique ha hG
  change has_energy G (Φ t '' S) W (e t - a)
  rw [← hsum, hext, add_sub_cancel_right]
  rwa [inter_eq_self_of_subset_right subset_union_left] at hb

end RemovableSingularityLean.RemovalCriteria
