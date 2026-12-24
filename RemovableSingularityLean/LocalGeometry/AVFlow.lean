/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartIntegrand
public import RemovableSingularityLean.Foundations.Flow
import RemovableSingularityLean.RemovalCriteria.SlideDisksEnergy
import RemovableSingularityLean.RemovalCriteria.WhiteChartFlow
import RemovableSingularityLean.RemovalCriteria.WhiteFlowCut
import RemovableSingularityLean.RemovalCriteria.WhitePatchFields
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Tactic.Linarith

/-!
# Local coordinate representation of the flow differential

§2. Cut off the ambient C¹ vector field in a single chart.
On a smaller neighborhood and a common time interval, uniqueness
identifies the resulting flow and its spatial differential with those
of the original field.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter RemovalCriteria
open scoped Bundle ContDiff Manifold Topology

local notation "I₃" => 𝓘(ℝ, E3)
local notation "J" => Ioo (-1 : ℝ) 1

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
  {e : OpenPartialHomeomorph N E3}

private theorem av_flow_differential {f : N → N} {g : E3 → E3} {y : E3}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hy : y ∈ e.target) (hg : g y ∈ e.target)
    (hd : MDifferentiableAt I₃ I₃ g y)
    (h : f ∘ e.symm =ᶠ[𝓝 y] e.symm ∘ g) :
    MDifferentiableAt I₃ I₃ f (e.symm y) ∧
    HEq (mfderiv I₃ I₃ f (e.symm y) ∘L chartLift e y)
      (chartLift e (g y) ∘L fderiv ℝ g y) := by
  have hs := (contMDiffAt_symm_of_mem_maximalAtlas he hg).mdifferentiableAt (by simp)
  have ht := (contMDiffAt_symm_of_mem_maximalAtlas he hy).mdifferentiableAt (by simp)
  have h₁ := (contMDiffAt_of_mem_maximalAtlas he (e.map_target hy)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt I₃ I₃ f (e.symm y) := by
    have hc := (hs.comp y hd).congr_of_eventuallyEq h
    have hc' : MDifferentiableAt I₃ I₃ (f ∘ e.symm) (e (e.symm y)) := by rwa [e.right_inv hy]
    apply (hc'.comp _ h₁).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds (e.map_target hy)] with x hx
    simp only [Function.comp_apply, e.left_inv hx]
  refine ⟨hf, ?_⟩
  have hm := h.mfderiv_eq (I := I₃) (I' := I₃)
  rw [mfderiv_comp _ hf ht, mfderiv_comp _ hs hd, mfderiv_eq_fderiv] at hm
  exact heq_of_eq hm

variable [IsManifold I₃ ∞ N] {X : (x : N) → TangentSpace I₃ x}
  {ε : ℝ} {Φ : ℝ → N → N}

/-- Localize the original flow and compare both the field and the
spatial differential. The time interval is uniform near the base point. -/
theorem av_flow_chart
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hε : 0 < ε) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε)) (p : N) :
    ∃ (e : OpenPartialHomeomorph N E3) (Y : E3 → E3) (Ψ : ℝ → E3 → E3),
      e ∈ IsManifold.maximalAtlas I₃ ∞ N ∧ p ∈ e.source ∧
      ContDiff ℝ 1 Y ∧ HasCompactSupport Y ∧ Ψ 0 = id ∧
      (∀ y, IsMIntegralCurveOn (I := I₃) (fun t => Ψ t y) Y J) ∧
      ∀ᶠ z : ℝ × E3 in 𝓝 (0, e p), z.2 ∈ e.target ∧ Ψ z.1 z.2 ∈ e.target ∧
        Φ z.1 (e.symm z.2) = e.symm (Ψ z.1 z.2) ∧
        X (e.symm z.2) = chartLift e z.2 (Y z.2) ∧
        MDifferentiableAt I₃ I₃ (Φ z.1) (e.symm z.2) ∧
        HEq (mfderiv I₃ I₃ (Φ z.1) (e.symm z.2) ∘L chartLift e z.2)
          (chartLift e (Ψ z.1 z.2) ∘L fderiv ℝ (Ψ z.1) z.2) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  let e := chartAt E3 p
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source E3 p
  obtain ⟨W, hW, hpW, hw, hc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) e.open_source (singleton_subset_iff.mpr hp)
  obtain ⟨ψ, P, _, _, hψ, hψp, _, hP, _, _, hs, _, _, hPX, _⟩ :=
    white_patch_fields hX hW (hpW (mem_singleton p)) (subset_univ _)
  obtain ⟨Y, hy, hsy, hYP⟩ := white_chart_field he hP hc hw hs
  let Z : E3 → E3 := Y
  have hZ : ContDiff ℝ 1 Z := contMDiff_vectorSpace_iff_contDiff.mp hy
  have hk : HasCompactSupport Z :=
    (hc.image_of_continuousOn (e.continuousOn.mono hw)).of_isClosed_subset
      (isClosed_tsupport Z) (hsy.trans (image_mono subset_closure))
  obtain ⟨Ψ, hΨ, hall, _⟩ := exists_complete_compact_field_flow hZ hk
  have hg (y : E3) := (hall y).isMIntegralCurveOn J
  have hreg := euclideanFlowRegularity_of_contDiff hZ hk 1 Ψ zero_lt_one hΨ hg
  have hW' : W ⊆ e.source := subset_closure.trans hw
  have hT : e '' W ⊆ e.target := (image_mono hW').trans e.mapsTo.image_subset
  obtain ⟨A, hA, hflow, him⟩ :=
    white_chart_flow he hy (hsy.trans hT) (hs.trans hW') hYP hΨ hg
  obtain ⟨δ, hδ, hle, hcut⟩ := white_flow_cut hψ hP
    (hc.of_isClosed_subset isClosed_closure (hs.trans subset_closure)) zero_lt_one hA hflow
  let I := Ioo (-(min ε δ)) (min ε δ)
  have hI : (0 : ℝ) ∈ I := ⟨neg_neg_of_pos (lt_min hε hδ), lt_min hε hδ⟩
  have hsub : I ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hJ : I ⊆ J := hsub.trans (Ioo_subset_Ioo (neg_le_neg hle) hle)
  have heq (t) (ht : t ∈ I) (y) (hy' : y ∈ e.target) (hn : 1 / 2 < ψ (e.symm y)) :
      Ψ t y ∈ e.target ∧ Φ t (e.symm y) = e.symm (Ψ t y) := by
    have hcurve : IsMIntegralCurveOn (fun s => A s (e.symm y)) X I := by
      intro s hs'
      have hnear : 1 / 8 ≤ ψ (A s (e.symm y)) := by
        linarith only [hn, (abs_lt.mp (hcut s (hsub hs') (e.symm y))).1]
      rw [← (hPX _ hnear).1]
      exact (hflow _).mono hJ s hs'
    have hsame : Φ t (e.symm y) = A t (e.symm y) :=
      isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hI hX
        ((hf _).mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)))
        hcurve (by rw [h₀, hA]) ht
    have hm : Ψ t y ∈ Ψ t '' (e '' ({e.symm y} ∩ e.source)) :=
      ⟨y, ⟨e.symm y, ⟨mem_singleton _, e.map_target hy'⟩, e.right_inv hy'⟩, rfl⟩
    rw [him t (hJ ht), image_singleton] at hm
    obtain ⟨w, ⟨hw', hws⟩, hwz⟩ := hm
    rw [mem_singleton_iff] at hw'
    subst w
    rw [← hwz, e.left_inv hws]
    exact ⟨e.map_source hws, hsame⟩
  have hn : ∀ᶠ y in 𝓝 (e p), 1 / 2 < ψ (e.symm y) :=
    (hψ.continuous.continuousAt.comp (e.continuousAt_symm (e.map_source hp))).eventually
      (lt_mem_nhds (by rw [e.left_inv hp, hψp]; norm_num : 1 / 2 < ψ (e.symm (e p))))
  refine ⟨e, Z, Ψ, he, hp, hZ, hk, hΨ, hg, ?_⟩
  filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.eventually_mem hI),
    continuousAt_snd.eventually (e.open_target.eventually_mem (e.map_source hp)),
    continuousAt_snd.eventually hn] with z ht hz hn'
  obtain ⟨hm, hez⟩ := heq z.1 ht z.2 hz hn'
  have hPX' := (hPX _ (show 1 / 8 ≤ ψ (e.symm z.2) by linarith only [hn'])).1
  refine ⟨hz, hm, hez, hPX'.symm.trans (hYP _ hz).symm, ?_⟩
  have hj : ContDiffAt ℝ 1 (Function.uncurry Ψ) (z.1, z.2) :=
    hreg.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hJ ht, mem_univ _⟩)
  have hd : MDifferentiableAt I₃ I₃ (Ψ z.1) z.2 :=
    ((hj.comp (f := fun x => (z.1, x)) z.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).mdifferentiableAt
  apply av_flow_differential he hz hm hd
  filter_upwards [e.open_target.eventually_mem hz,
    (hψ.continuous.continuousAt.comp (e.continuousAt_symm hz)).eventually
      (lt_mem_nhds hn')] with y hy' hy''
  exact (heq z.1 ht y hy' hy'').2

end RemovableSingularityLean.LocalGeometry
