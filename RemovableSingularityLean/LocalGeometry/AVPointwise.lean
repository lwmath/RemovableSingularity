/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVRateChart
public import RemovableSingularityLean.LocalGeometry.AVRegular
import RemovableSingularityLean.LocalGeometry.AVCompare
import RemovableSingularityLean.LocalGeometry.AVJet
import RemovableSingularityLean.LocalGeometry.AVFlow

/-!
# First variation before integration

§2. On a neighborhood of each unit normal the transported
density has a jointly continuous time derivative. Obtain a genuine
derivative in each fiber and retain a common neighborhood for the
spatial determinant and area vector.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle
open scoped Bundle Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {e : OpenPartialHomeomorph N E3}
  {X : (x : N) → TangentSpace I₃ x} {Φ : ℝ → N → N} {ε : ℝ}
open RemovalCriteria
local notation "End₃" => E3 →L[ℝ] E3
local notation "J" => (E3 × E3) × (E3 × (E3 →L[ℝ] E3))
local notation "T" => TangentBundle I₃ N

theorem av_pointwise
    (hG : elliptic_integrand G)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hε : 0 < ε) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (p : AVUnit N) :
    HasDerivAt (fun t => avValue G Φ t p) (avRate G X p.val.1 p.val.2) 0 ∧
    ∀ᶠ u in 𝓝 ((0 : ℝ),p), avRegular (avValue G Φ) u ∧
      Function.Bijective (mfderiv I₃ I₃ (Φ u.1) u.2.val.1) ∧
      ContinuousAt (fun v : ℝ × AVUnit N => avMoved (Φ v.1) v.2) u := by
  obtain ⟨e,Y,Ψ,he,hp,hY,hk,hΨ,hg,hh⟩ := av_flow_chart hX hε h₀ hf p.val.1
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hs := contMDiffOn_symm_of_mem_maximalAtlas he
  have hb : Continuous (fun q : AVUnit N => q.val.1) :=
    (FiberBundle.continuous_proj E3 (fun x : N => TangentSpace I₃ x)).comp continuous_subtype_val
  let x := fun q : AVUnit N => e q.val.1
  let z := avCoord e
  have hx : ∀ᶠ q in 𝓝 p, ContinuousAt x q ∧ ContinuousAt z q := by
    filter_upwards [hb.continuousAt.eventually (e.open_source.eventually_mem hp)] with q hq
    exact ⟨(e.continuousAt hq).comp (x := q) (f := fun q : AVUnit N => q.val.1) hb.continuousAt,av_coord_continuous hc hs q hq⟩
  let Q : ℝ × AVUnit N → J :=
    fun u => ((x u.2,z u.2),Ψ u.1 (x u.2),fderiv ℝ (Ψ u.1) (x u.2))
  obtain ⟨hj,hd⟩ := av_jet hY hk hΨ hg
  obtain ⟨h₁,h₂,hm⟩ := hd (x p)
  have ht : ContinuousAt (fun u : ℝ × AVUnit N => (u.1,x u.2)) (0,p) :=
    continuousAt_fst.prodMk (hx.self_of_nhds.1.comp (x := ((0:ℝ),p)) (f := Prod.snd) continuousAt_snd)
  have hh' : ∀ᶠ u in 𝓝 ((0 : ℝ),p),
      Function.Bijective (mfderiv I₃ I₃ (Φ u.1) u.2.val.1) ∧
      avMoved (Φ u.1) u.2 = avChartArea e (Q u) ∧
      avValue G Φ u.1 u.2 = avChartValue e G (Q u) ∧
      ContinuousAt (avChartArea e ∘ Q) u := by
    filter_upwards [ht.eventually hh,ht.eventually hm,
      (continuousAt_snd (p := ((0 : ℝ),p))).eventually hx,
      (hb.continuousAt.comp (f := Prod.snd) (continuousAt_snd (p := ((0 : ℝ),p)))).eventually
        (e.open_source.eventually_mem hp),
      continuousAt_fst.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)]
      with u hu hm' hq hu' hj'
    obtain ⟨hL,hA,hV⟩ := av_compare hc hs hG u.2 hu' hu.2.1 hm' hu.2.2.1 hu.2.2.2.2.2
    refine ⟨hL,hA,hV,(av_chart_area_continuous hc hs (Q u) hu.1 hu.2.1).comp ?_⟩
    have hc' : ContinuousAt (fun v : ℝ × AVUnit N => (v.1,x v.2)) u :=
      continuousAt_fst.prodMk (hq.1.comp (x := u) (f := Prod.snd) continuousAt_snd)
    exact ((hq.1.prodMk hq.2).comp (x := u) (f := Prod.snd) continuousAt_snd).prodMk ((hj (u.1,x u.2) hj').comp (x := u) (f := fun v : ℝ × AVUnit N => (v.1,x v.2)) hc')
  have hv : Function.uncurry (avValue G Φ) =ᶠ[𝓝 ((0 : ℝ),p)] avChartValue e G ∘ Q :=
    hh'.mono fun _ hu => hu.2.2.1
  constructor
  · have h : ∀ᶠ r in 𝓝 (x p), X (e.symm r) = chartLift e r (Y r) :=
      ((continuousAt_const.prodMk_nhds continuousAt_id).eventually hh).mono
        fun _ h => h.2.2.2.1
    apply (av_rate_chart hc hs hG hX hY hΨ p hp h h₁ h₂).congr_of_eventuallyEq
    exact hv.comp_tendsto (continuousAt_id.prodMk_nhds continuousAt_const)
  · have hr := av_jet_regular hY hk hΨ hg hx
      (av_chart_value_smooth hc hs hG (e.map_source hp) (av_coord_ne hc hs p hp))
    filter_upwards [hr,hh',hh'.eventually_nhds,hv.eventuallyEq_nhds] with u hu hu' hn hv'
    exact ⟨hu.congr hv',hu'.1,hu'.2.2.2.congr (hn.mono fun _ h => h.2.1.symm)⟩

end RemovableSingularityLean.LocalGeometry
