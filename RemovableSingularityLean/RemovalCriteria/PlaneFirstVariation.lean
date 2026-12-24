/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.PlaneWindow
public import RemovableSingularityLean.RemovalCriteria.SlideDisksEnergy
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.NormNum

/-!
# Measured first variation in a unit chart

§2. The metric is included in G.
All open subdomains, including punctured ones, use the same normalized measure.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Bundle Set Filter MeasureTheory LocalGeometry
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => Metric.ball (0 : E3) 1
variable {G : E3 → E3 → ℝ} {S V W : Set E3} {Y : E3 → E3}
  {ε : ℝ} {Φ : ℝ → E3 → E3}

/-- In a unit chart a compactly supported C¹ field gives a genuine
measured energy near zero. Every such energy has the derivative in
§2 for each measurable choice of unit normals. -/
theorem unit_chart_flow_derivative
    (hh : ∀ y ∈ B, ∀ (v : E3) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hp : proper_in S V)
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ V) (hb : closure W ⊆ B)
    (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W)
    (hε : 0 < ε) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-ε) ε)) :
    (∃ (r : ℝ) (e : ℝ → ℝ), 0 < r ∧ r ≤ ε ∧
      ∀ t ∈ Ioo (-r) r, has_energy (N := E3) G (Φ t '' S) W (e t)) ∧
    ∀ e : ℝ → ℝ, (∀ᶠ t in 𝓝 0, has_energy (N := E3) G (Φ t '' S) W (e t)) →
      ∀ ν : E3 → E3, Measurable ν → (∀ x ∈ S, euclideanUnitNormal S x (ν x)) →
        IntegrableOn (fun x => firstVariationDensity G Y x (ν x)) (S ∩ W) (surfaceMeasure E3) ∧
        HasDerivAt e (∫ x in S ∩ W, firstVariationDensity G Y x (ν x) ∂(surfaceMeasure E3)) 0 := by
  let : IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : E3 => TangentSpace I₃ x) :=
    ⟨(riemannianMetricVectorSpace E3).inner, (riemannianMetricVectorSpace E3).contMDiff.of_le
      le_top, fun _ _ _ => rfl⟩
  have hC1 (x) (hx : x ∈ S) : ∃ f : E3 → ℝ, defines_surface_at 1 f S x := by
    obtain ⟨f, hh, hd⟩ := hs x hx
    exact ⟨f, hh.of_le (by norm_num), hd⟩
  have hm := (measurableSet_gap_surface hs).inter ho.measurableSet
  have hμ : surfaceMeasure E3 (S ∩ W) < ⊤ :=
    (measure_mono (inter_subset_inter_right S subset_closure)).trans_lt
      (finite_area_of_compact_c1 hC1 (hp.isCompact_inter hk hw) inter_subset_left)
  have hc : HasCompactSupport Y :=
    hk.of_isClosed_subset (isClosed_tsupport Y) (hsub.trans subset_closure)
  have hX := contMDiff_vectorSpace_iff_contDiff.mpr hY
  have hreg := euclideanFlowRegularity_of_contDiff hY hc ε Φ hε h₀ hf
  let I := Ioo (-ε) ε
  have hlocal (p : ℝ × E3) (hp : p.1 ∈ I) :
      ContDiffAt ℝ 1 (Function.uncurry Φ) p :=
    hreg.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  have hφ (t) (ht : t ∈ I) : ContDiff ℝ 1 (Φ t) :=
    contDiff_iff_contDiffAt.mpr fun x => (hlocal (t,x) ht).comp (f := fun z => (t,z)) x
      (contDiffAt_const.prodMk contDiffAt_id)
  have hj : ContinuousOn (fun p : ℝ × E3 => (Φ p.1 p.2, fderiv ℝ (Φ p.1) p.2))
      (I ×ˢ univ) := by
    refine hreg.continuousOn.prodMk ?_
    intro p hp
    have hu : ContDiffAt ℝ 1 (Function.uncurry fun q : ℝ × E3 => Φ q.1) (p, p.2) :=
      (hlocal p hp.1).comp (f := fun q : (ℝ × E3) × E3 => (q.1.1, q.2)) (p, p.2)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (hu.fderiv (m := 0) contDiffAt_snd (by norm_num)).continuousAt.continuousWithinAt
  have hv := hasDerivAt_spatial_flow hY hε h₀ hf hφ hj
  have hj' := hj.mono (prod_mono (Subset.refl _) (subset_univ (closure W)))
  obtain ⟨r, hr, hri, hdet⟩ := exists_regular_flow_interval h₀ hε hk hb hj'
  constructor
  · obtain ⟨ν, hν, _, hn⟩ := exists_measurable_unit_normal hs
    have hle : r ≤ ε := (hri (right_mem_Icc.mpr (neg_le_self hr.le))).2.le
    refine ⟨r, (fun t => ∫ x in S ∩ W, cofactorDensity G Φ t x (ν x) ∂(surfaceMeasure E3)),
      hr, hle, ?_⟩
    intro t ht
    have hu := hri (Ioo_subset_Icc_self ht)
    have hu' : -t ∈ I := ⟨neg_lt_neg hu.2, neg_lt.mp hu.1⟩
    have hrev : Function.RightInverse (Φ (-t)) (Φ t) := by
      simpa only [neg_neg] using (variation_flow_leftInverse hX h₀ hf hu').rightInverse
    exact has_energy_cofactor_image hh hg hs ho hk hm hμ hν hn (hφ _ hu) (hφ _ hu')
      (variation_flow_leftInverse hX h₀ hf hu) hrev (hdet t (Ioo_subset_Icc_self ht))
      (variation_flow_inter hX h₀ hf hsub hu)
  · intro e he ν hν hn
    obtain ⟨hi, hd⟩ := hasDerivAt_integral_cofactorDensity hh hg hm hμ hν
      (fun x hx => (hn x hx.1).1) hk hb (inter_subset_right.trans subset_closure)
      hY hε h₀ hf hj' (fun x _ => hv x)
    refine ⟨hi, hd.congr_of_eventuallyEq ?_⟩
    filter_upwards [he, Icc_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht hu
    have hφt := hφ t (hri hu)
    have hiφ := variation_flow_injective hX h₀ hf (hri hu)
    exact cofactor_energy_integral hh hm hν (fun x hx => hn x hx.1) hiφ hφt
      (fun x hx => hdet t hu x (subset_closure hx)) (variation_flow_inter hX h₀ hf hsub (hri hu))
      (cofactor_area_of_embedded hs ho hν hn hφt hiφ
        (fun x hx => (hdet t hu x (subset_closure hx.2)).2)) ht

/-- The window formula gives an equivalent stationarity test on every
open subdomain of the normalized chart, with no premise on the area. -/
theorem stationary_iff_unit_chart_integral
    (hh : ∀ y ∈ B, ∀ (v : E3) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hp : proper_in S V) (hb : V ⊆ B) :
    stationary (N := E3) G S V ↔
      ∀ Y : E3 → E3, ContDiff ℝ 1 Y →
        ∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ V → tsupport Y ⊆ W →
          ∀ ν : E3 → E3, Measurable ν → (∀ x ∈ S, euclideanUnitNormal S x (ν x)) →
            (∫ x in S ∩ W, firstVariationDensity G Y x (ν x) ∂(surfaceMeasure E3)) = 0 := by
  constructor
  · intro hstat Y hY W ho hk hw hsub ν hν hn
    obtain ⟨ε, Φ, e, hε, h₀, hf, he, hd⟩ :=
      hstat Y (contMDiff_vectorSpace_iff_contDiff.mpr hY) W ho hk hw hsub
    have hgerm : ∀ᶠ t in 𝓝 0, has_energy (N := E3) G (Φ t '' S) W (e t) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
      exact he t ht
    have hd' := (unit_chart_flow_derivative hh hg hs hp ho hk hw (hw.trans hb) hY hsub
      hε h₀ hf).2 e hgerm ν hν hn
    exact hd'.2.unique hd
  · intro hzero X hX W ho hk hw hsub
    let Y : E3 → E3 := X
    have hY : ContDiff ℝ 1 Y := contMDiff_vectorSpace_iff_contDiff.mp hX
    have hsub' : tsupport Y ⊆ W := hsub
    have hc : HasCompactSupport Y :=
      hk.of_isClosed_subset (isClosed_tsupport Y) (hsub'.trans subset_closure)
    obtain ⟨Φ, h₀, hf, _⟩ := exists_complete_compact_field_flow hY hc
    obtain ⟨⟨r, e, hr, _, he⟩, hder⟩ := unit_chart_flow_derivative hh hg hs hp ho hk hw
      (hw.trans hb) hY hsub' zero_lt_one h₀ (fun x => (hf x).isMIntegralCurveOn _)
    obtain ⟨ν, hν, _, hn⟩ := exists_measurable_unit_normal hs
    have hgerm : ∀ᶠ t in 𝓝 0, has_energy (N := E3) G (Φ t '' S) W (e t) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
      exact he t ht
    have hd := (hder e hgerm ν hν hn).2
    rw [hzero Y hY W ho hk hw hsub' ν hν hn] at hd
    exact ⟨r, Φ, e, hr, h₀, fun x => (hf x).isMIntegralCurveOn _, he, hd⟩

end RemovableSingularityLean.RemovalCriteria
