/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Flow
import RemovableSingularityLean.RemovalCriteria.SlideDisksEnergy
import RemovableSingularityLean.RemovalCriteria.WhiteChartFlow
import RemovableSingularityLean.RemovalCriteria.WhiteFlowCut
import RemovableSingularityLean.RemovalCriteria.WhitePatchFields
import Mathlib.Tactic.Linarith

/-!
# Local C¹ dependence of the ambient variation on its initial point

§1 and §2. Localize the field in a chart, use the Euclidean
flow there, and shorten the common interval so that trajectories starting
in a smaller neighborhood solve the original equation throughout.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Bundle Set Filter
open scoped Bundle ContDiff Manifold Topology

local notation "I₃" => 𝓘(ℝ, E3)
local notation "J" => Ioo (-1 : ℝ) 1

private theorem plane_chart_flow {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
    [IsManifold I₃ ∞ N] {P : (x : N) → TangentSpace I₃ x}
    {e : OpenPartialHomeomorph N E3} {W : Set N}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hP : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (P x)))
    (hc : IsCompact (closure W)) (hw : closure W ⊆ e.source)
    (hs : closure {x | P x ≠ 0} ⊆ W) :
    ∃ Φ : ℝ → N → N, Φ 0 = id ∧
      (∀ x, IsMIntegralCurveOn (fun t => Φ t x) P J) ∧
      ∀ t ∈ J, ∀ x ∈ e.source, ContMDiffAt I₃ I₃ 1 (Φ t) x := by
  obtain ⟨Y, hy, hsy, hYP⟩ := white_chart_field he hP hc hw hs
  let Z : E3 → E3 := Y
  have hZ : ContDiff ℝ 1 Z := contMDiff_vectorSpace_iff_contDiff.mp hy
  have hk : HasCompactSupport Z :=
    (hc.image_of_continuousOn (e.continuousOn.mono hw)).of_isClosed_subset
      (isClosed_tsupport Z) (hsy.trans (image_mono subset_closure))
  obtain ⟨Ψ, h₀, hall, _⟩ := exists_complete_compact_field_flow hZ hk
  have hf (y : E3) := (hall y).isMIntegralCurveOn J
  have hreg := euclideanFlowRegularity_of_contDiff hZ hk 1 Ψ zero_lt_one h₀ hf
  have hW : W ⊆ e.source := subset_closure.trans hw
  have hT : e '' W ⊆ e.target := (image_mono hW).trans e.mapsTo.image_subset
  obtain ⟨Φ, hΦ, hflow, him⟩ :=
    white_chart_flow he hy (hsy.trans hT) (hs.trans hW) hYP h₀ hf
  refine ⟨Φ, hΦ, hflow, ?_⟩
  intro t ht x hx
  have heq (z : N) (hz : z ∈ e.source) :
      Ψ t (e z) ∈ e.target ∧ Φ t z = e.symm (Ψ t (e z)) := by
    have hm : Ψ t (e z) ∈ Ψ t '' (e '' ({z} ∩ e.source)) :=
      ⟨e z, ⟨z, ⟨mem_singleton z, hz⟩, rfl⟩, rfl⟩
    rw [him t ht, image_singleton] at hm
    obtain ⟨w, ⟨hw', hws⟩, hwz⟩ := hm
    rw [mem_singleton_iff] at hw'
    subst w
    rw [← hwz, e.left_inv hws]
    exact ⟨e.map_source hws, rfl⟩
  have hc' : ContDiffAt ℝ 1 (Function.uncurry Ψ) (t, e x) :=
    hreg.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  have hΨ : ContMDiffAt I₃ I₃ 1 (Ψ t) (e x) :=
    contMDiffAt_iff_contDiffAt.mpr (hc'.comp (f := fun z => (t, z)) (e x)
      (contDiffAt_const.prodMk contDiffAt_id))
  have h₁ : ContMDiffAt I₃ I₃ 1 e x :=
    (contMDiffAt_of_mem_maximalAtlas he hx).of_le (by simp)
  have h₂ : ContMDiffAt I₃ I₃ 1 e.symm (Ψ t (e x)) :=
    (contMDiffAt_symm_of_mem_maximalAtlas he (heq x hx).1).of_le (by simp)
  apply (h₂.comp (f := Ψ t ∘ e) x (hΨ.comp x h₁)).congr_of_eventuallyEq
  exact (e.open_source.eventually_mem hx).mono fun z hz => (heq z hz).2

/-- Local trajectories for the original C¹ field, with one time interval
for an open neighborhood of starting points. -/
theorem plane_local_flow {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
    [IsManifold I₃ ∞ N] {X : (x : N) → TangentSpace I₃ x}
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x))) (p : N) :
    ∃ (ε : ℝ) (V : Set N) (Φ : ℝ → N → N), 0 < ε ∧ IsOpen V ∧ p ∈ V ∧
      ∀ x ∈ V, Φ 0 x = x ∧ IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε) ∧
        ∀ t ∈ Ioo (-ε) ε, ContMDiffAt I₃ I₃ 1 (Φ t) x := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  let e := chartAt E3 p
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source E3 p
  obtain ⟨W, hW, hpW, hw, hc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) e.open_source (singleton_subset_iff.mpr hp)
  obtain ⟨ψ, P, _, _, hψ, hψp, hψW, hP, _, _, hs, _, _, hPX, _⟩ :=
    white_patch_fields hX hW (hpW (mem_singleton p)) (subset_univ _)
  obtain ⟨Φ, h₀, hf, hreg⟩ := plane_chart_flow he hP hc hw hs
  obtain ⟨ε, hε, hle, hcut⟩ := white_flow_cut hψ hP
    (hc.of_isClosed_subset isClosed_closure (hs.trans subset_closure)) zero_lt_one h₀ hf
  have hsub := Ioo_subset_Ioo (neg_le_neg hle) hle
  refine ⟨ε, {x | 1 / 2 < ψ x}, Φ, hε, isOpen_lt continuous_const hψ.continuous,
    by norm_num [mem_ofPred_eq, hψp], ?_⟩
  intro x hx
  change 1 / 2 < ψ x at hx
  have hxs := hw (subset_closure (hψW (show 0 < ψ x by linarith only [hx])))
  refine ⟨by rw [h₀]; rfl, ?_, fun t ht => hreg t (hsub ht) x hxs⟩
  intro t ht
  have hnear : 1 / 8 ≤ ψ (Φ t x) := by
    linarith only [hx, (abs_lt.mp (hcut t ht x)).1]
  rw [← (hPX _ hnear).1]
  exact (hf x).mono hsub t ht

end RemovableSingularityLean.RemovalCriteria
