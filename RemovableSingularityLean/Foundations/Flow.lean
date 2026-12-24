/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.Foundations.Density
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Independence of the flow and the localized variations

§1 and §2. Uniqueness for the actual ambient integral
curves yields equality on one common time interval for every initial
point. Energy uniqueness then identifies the first and second variation
tests with the corresponding conditions on any chosen energy germ.
-/

public section

open Bundle Set Filter
open scoped Bundle ContDiff Manifold Topology

namespace RemovableSingularityLean

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    {X : (x : N) → TangentSpace I₃ x} {ε δ : ℝ} {Φ Ψ : ℝ → N → N}

/-- The interval of equality is uniform in the initial point. -/
theorem variation_flow_eq
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hε : 0 < ε) (hδ : 0 < δ)
    (hφ : Φ 0 = id) (hψ : Ψ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (hg : ∀ x, IsMIntegralCurveOn (fun t => Ψ t x) X (Ioo (-δ) δ)) :
    EqOn Φ Ψ (Ioo (-(min ε δ)) (min ε δ)) := by
  have hp := lt_min hε hδ
  intro t ht
  funext x
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (show (0 : ℝ) ∈ Ioo (-(min ε δ)) (min ε δ) from ⟨neg_neg_of_pos hp, hp⟩) hx
    ((hf x).mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)))
    ((hg x).mono (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)))
    (show Φ 0 x = Ψ 0 x by rw [hφ, hψ]) ht

/-- For every time in the interval, distinct starting points stay distinct. -/
theorem variation_flow_injective
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hφ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    {t : ℝ} (ht : t ∈ Ioo (-ε) ε) : Function.Injective (Φ t) := by
  intro x y he
  have hp : 0 < ε := by linarith [ht.1, ht.2]
  have h : Φ 0 x = Φ 0 y := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    ht hx (hf x) (hf y) he (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨neg_neg_of_pos hp, hp⟩)
  rwa [hφ] at h

/-- Points outside the support stay fixed. -/
theorem variation_flow_fixed
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hφ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    {x : N} (hz : X x = 0) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) : Φ t x = x := by
  have hp : 0 < ε := by linarith [ht.1, ht.2]
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨neg_neg_of_pos hp, hp⟩) hx
    (hf x) ((isMIntegralCurve_const hz).isMIntegralCurveOn _)
    (show Φ 0 x = x by rw [hφ]; rfl) ht

/-- Localization commutes with the image under the flow. -/
theorem variation_flow_inter {S W : Set N}
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hφ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (hs : closure {x | X x ≠ 0} ⊆ W) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    (Φ t '' S) ∩ W = Φ t '' (S ∩ W) := by
  have hfix (x) (h : x ∉ W) : Φ t x = x := variation_flow_fixed hx hφ hf
    (Classical.byContradiction fun hn => h (hs (subset_closure hn))) ht
  ext y
  constructor
  · rintro ⟨⟨x, hxs, rfl⟩, hxw⟩
    exact ⟨x, ⟨hxs, Classical.byContradiction fun h => h (hfix x h ▸ hxw)⟩, rfl⟩
  · rintro ⟨x, ⟨hxs, hxw⟩, rfl⟩
    refine ⟨⟨x, hxs, rfl⟩, ?_⟩
    by_contra hn
    exact hn ((variation_flow_injective hx hφ hf ht (hfix _ hn)).symm ▸ hxw)

variable [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
    [MeasurableSpace N] [BorelSpace N]
    {G : (x : N) → TangentSpace I₃ x → ℝ} {S V W : Set N} {e : ℝ → ℝ}

/-- The existential variation test applies to any prescribed realization
of the energy germ for the same field on the same window. -/
theorem variation_test.energy_germ {test : (ℝ → ℝ) → Prop}
    (h : variation_test G S V test) (hG : elliptic_integrand G)
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hs : closure {x | X x ≠ 0} ⊆ W)
    (hε : 0 < ε) (hφ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (he : ∀ᶠ t in 𝓝 0, has_energy G (Φ t '' S) W (e t)) :
    ∃ a : ℝ → ℝ, e =ᶠ[𝓝 0] a ∧ test a := by
  obtain ⟨δ, Ψ, a, hδ, hψ, hg, ha, ht⟩ := h X hx W ho hc hw hs
  refine ⟨a, ?_, ht⟩
  have hp := lt_min hε hδ
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hp) hp, he] with t htime het
  rw [variation_flow_eq hx hε hδ hφ hψ hf hg htime] at het
  exact het.unique (ha t (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _))
    (min_le_right _ _) htime)) hG

/-- The measured first variation of any such flow is zero. -/
theorem stationary.hasDerivAt_zero
    (h : stationary G S V) (hG : elliptic_integrand G)
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hs : closure {x | X x ≠ 0} ⊆ W)
    (hε : 0 < ε) (hφ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (he : ∀ᶠ t in 𝓝 0, has_energy G (Φ t '' S) W (e t)) :
    HasDerivAt e 0 0 := by
  obtain ⟨_, heq, ha⟩ := variation_test.energy_germ h hG hx ho hc hw hs hε hφ hf he
  exact ha.congr_of_eventuallyEq heq

/-- Stability controls the actual second derivative of that same germ,
with differentiability of the first function on a neighborhood. -/
theorem stable.second_derivative
    (h : stable G S V) (hG : elliptic_integrand G)
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hs : closure {x | X x ≠ 0} ⊆ W)
    (hε : 0 < ε) (hφ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (he : ∀ᶠ t in 𝓝 0, has_energy G (Φ t '' S) W (e t)) :
    (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ e t) ∧ DifferentiableAt ℝ (deriv e) 0 ∧
      0 ≤ deriv (deriv e) 0 := by
  obtain ⟨_, heq, d, b, hb, hd, hd'⟩ := variation_test.energy_germ h hG hx ho hc hw hs hε hφ hf he
  have hde : ∀ᶠ t in 𝓝 0, HasDerivAt e (d t) t := by
    filter_upwards [heq.eventuallyEq_nhds, hd] with t ht ht'
    exact ht'.congr_of_eventuallyEq ht
  have hde' : HasDerivAt (deriv e) b 0 :=
    hd'.congr_of_eventuallyEq (hde.mono fun _ ht => ht.deriv)
  exact ⟨hde.mono fun _ ht => ht.differentiableAt, hde'.differentiableAt, hde'.deriv.symm ▸ hb⟩

end RemovableSingularityLean
