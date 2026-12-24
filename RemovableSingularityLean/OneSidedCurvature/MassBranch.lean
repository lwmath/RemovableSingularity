/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassMinimizer
import RemovableSingularityLean.LocalGeometry.GraphUniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-!
# Uniqueness from a common subarc of two minimizing paths

§2 and §4. At any interior time the two paths can be lifted
to the same chart if they meet there. An overlap gives equality in
phase space. Uniqueness of the graph flow then extends the overlap.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {S U : Set E3} {γ β : ℝ → E3} {T t : ℝ}

private theorem mass_lift_phase {u : Plane → ℝ} {D : Set Plane} {X : Plane → E3}
    (h : IsMetricGraph u D X S) (ht : t ∈ Ioo 0 T)
    (hm : MapsTo γ (Icc 0 T) S) (hl : LipschitzOnWith 1 γ (Icc 0 T))
    (he : intrinsicEDist S (γ 0) (γ T) = ENNReal.ofReal T)
    (hn : X '' D ∈ 𝓝[S] (γ t)) :
    ∃ z : ℝ → Plane × Plane, ∀ᶠ s in 𝓝 t,
      HasDerivAt z (graphSpray u (z s)) s ∧ (z s).1 ∈ D ∧ X (z s).1 = γ s := by
  obtain ⟨a,b,_,_,_,hab,x,y,z,hz,hX⟩ :=
    h.local_geodesic_of_minimizer (ht.1.trans ht.2) hm hl he (Ioo_subset_Icc_self ht) hn
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)] at hab
  refine ⟨fun s => z (s - a),?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hab] with s hs
  have hsi : s ∈ Ioo a b := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hs
  have hr : s - a ∈ Ioo 0 (b - a) := ⟨sub_pos.mpr hsi.1,sub_lt_sub_right hsi.2 _⟩
  have hr' := Ioo_subset_Icc_self hr
  refine ⟨?_,hz.2.2.2.1 _ hr',?_⟩
  · have hd := (hz.2.2.1 _ hr').hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have hd' := hd.scomp s ((hasDerivAt_id' s).sub_const a)
    rw [one_smul] at hd'
    exact hd'
  · simpa only [add_sub_cancel] using hX _ hr'

theorem mass_minimizers_agree (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U)
    (hm : MapsTo γ (Icc 0 T) S) (hl : LipschitzOnWith 1 γ (Icc 0 T))
    (he : intrinsicEDist S (γ 0) (γ T) = ENNReal.ofReal T)
    (hm' : MapsTo β (Icc 0 T) S) (hl' : LipschitzOnWith 1 β (Icc 0 T))
    (he' : intrinsicEDist S (β 0) (β T) = ENNReal.ofReal T)
    (hstart : ∃ t ∈ Ioo 0 T, γ =ᶠ[𝓝 t] β) :
    EqOn γ β (Ioo 0 T) := by
  let A := interior {s | γ s = β s}
  have ha (s : ℝ) : s ∈ A ↔ γ =ᶠ[𝓝 s] β := mem_interior_iff_mem_nhds
  obtain ⟨r,hr,hg⟩ := hstart
  suffices hh : Ioo 0 T ⊆ A from fun s h => ((ha s).mp (hh h)).self_of_nhds
  refine isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_interior
    ⟨r,hr,(ha r).mpr hg⟩ ?_
  rintro t ⟨ht,ht'⟩
  have ht'' : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht'.1 ht'.2
  have hEq : γ t = β t := by
    by_contra hne
    have hne' : ∀ᶠ s in 𝓝 t, γ s ≠ β s := by
      have hh := ((hl.continuousOn.continuousAt ht'').sub
        (hl'.continuousOn.continuousAt ht'')).eventually_ne (sub_ne_zero.mpr hne)
      exact hh.mono fun _ h => sub_ne_zero.mp h
    obtain ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp ht _ hne'
    exact hq ((ha q).mp hq').self_of_nhds
  obtain ⟨u,D,X,hX,hn⟩ := mass_metric_chart hs hp ho (hm (Ioo_subset_Icc_self ht'))
  obtain ⟨z,hz⟩ := mass_lift_phase hX ht' hm hl he hn
  obtain ⟨w,hw⟩ := mass_lift_phase hX ht' hm' hl' he' (hEq ▸ hn)
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (hz.and hw)
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp ht _ (Metric.ball_mem_nhds t hε)
  have heq : (fun s => (z s).1) =ᶠ[𝓝 v] (fun s => (w s).1) := by
    filter_upwards [isOpen_ball.mem_nhds hv,(ha v).mp hv'] with s hvs h
    obtain ⟨⟨_,hzs,hz'⟩,_,hws,hw'⟩ := hh hvs
    exact hX.injOn hzs hws (hz'.trans (h.trans hw'.symm))
  have hph : z v = w v := by
    obtain ⟨⟨hd,_,_⟩,hd',_,_⟩ := hh hv
    have hz' : HasDerivAt (fun s => (z s).1) (z v).2 v :=
      (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt v hd
    have hw' : HasDerivAt (fun s => (w s).1) (w v).2 v :=
      (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt v hd'
    exact Prod.ext heq.self_of_nhds (hz'.unique (hw'.congr_of_eventuallyEq heq))
  have hzw := eqOn_graph_integralCurve (by simp) hX.1 hX.2.1 (convex_ball t ε)
    (z := z) (w := w) (fun s h => (hh h).1.1.hasDerivWithinAt)
    (fun s h => (hh h).2.1.hasDerivWithinAt)
    (fun s h => (hh h).1.2.1) (fun s h => (hh h).2.2.1) hv hph
  apply (ha t).mpr
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs'
  rw [← (hh hs').1.2.2, ← (hh hs').2.2.2, hzw hs']

end RemovableSingularityLean.OneSidedCurvature
