/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideDisksSecond
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Second variation in a window avoiding the puncture

§2. Localize the punctured first variation before applying
the cofactor Hessian formula. The flow argument adapts SlideDisksForm
to avoid assuming stationarity across the missing point.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open RemovalCriteria

open Filter Topology Metric Set MeasureTheory
open scoped ENNReal RealInnerProductSpace Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "B" => ball (0 : E) 1
local notation "I₃" => 𝓘(ℝ, E)

local notation "P₀" => B \ {(0 : E)}

variable {S W : Set E} {G : E → E → ℝ} {ν Y : E → E}
variable {δ l : ℝ} {Φ : ℝ → E → E} {e : ℝ → ℝ}

private theorem sv_cofactor_germ_on_window
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hs : embedded_surface S) (ho : IsOpen W) (hk : IsCompact (closure W))
    (hw : closure W ⊆ B) (hm : MeasurableSet (S ∩ W))
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W)
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (he : ∀ t ∈ Ioo (-δ) δ, has_energy (N := E) G (Φ t '' S) W (e t)) :
    (∀ t ∈ Ioo (-δ) δ, ContDiff ℝ 1 (Φ t)) ∧
    ContinuousOn (fun p : ℝ × E => (Φ p.1 p.2, fderiv ℝ (Φ p.1) p.2))
      (Ioo (-δ) δ ×ˢ univ) ∧
    e =ᶠ[𝓝 0] fun t => ∫ x in S ∩ W, cofactorDensity G Φ t x (ν x) ∂(surfaceMeasure E) := by
  have hY' := contMDiff_vectorSpace_iff_contDiff.mpr hY
  have hsup : HasCompactSupport Y :=
    hk.of_isClosed_subset (isClosed_tsupport Y) (hsub.trans subset_closure)
  have hc := euclideanFlowRegularity_of_contDiff hY hsup δ Φ hδ h₀ hf
  let I := Ioo (-δ) δ
  have ha (p : ℝ × E) (hp : p.1 ∈ I) : ContDiffAt ℝ 1 (Function.uncurry Φ) p :=
    hc.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  have hφ (t) (ht : t ∈ I) : ContDiff ℝ 1 (Φ t) :=
    contDiff_iff_contDiffAt.mpr fun x => (ha (t,x) ht).comp (f := fun z => (t,z)) x
      (contDiffAt_const.prodMk contDiffAt_id)
  have hj : ContinuousOn (fun p : ℝ × E => (Φ p.1 p.2, fderiv ℝ (Φ p.1) p.2))
      (I ×ˢ univ) := by
    refine hc.continuousOn.prodMk ?_
    intro p hp
    have hg : ContDiffAt ℝ 1 (Function.uncurry fun q : ℝ × E => Φ q.1) (p, p.2) :=
      (ha p hp.1).comp (f := fun q : (ℝ × E) × E => (q.1.1, q.2)) (p, p.2)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (hg.fderiv (m := 0) contDiffAt_snd (by norm_num)).continuousAt.continuousWithinAt
  have hj' := hj.mono (prod_mono (Subset.refl _) (subset_univ (closure W)))
  obtain ⟨r, hr, hri, hreg⟩ := exists_regular_flow_interval h₀ hδ hk hw hj'
  refine ⟨hφ, hj, ?_⟩
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
  have hu := hri ht
  have hi := variation_flow_injective hY' h₀ hf hu
  have hreg' (x) (hx : x ∈ W) := hreg t ht x (subset_closure hx)
  exact cofactor_energy_integral hh hm hν (fun x hx => hn x hx.1) hi (hφ _ hu)
    hreg' (variation_flow_inter hY' h₀ hf hsub hu)
    (cofactor_area_of_embedded hs ho hν hn (hφ _ hu) hi
      (fun x hx => (hreg' x hx.2).2)) (he t hu)

private theorem sv_window_first_variation (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hstat : stationary (N := E) G S P₀)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ P₀)
    (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W) :
    (∫ x in S ∩ W, firstVariationDensity G Y x (ν x) ∂(surfaceMeasure E)) = 0 := by
  have hsupp : HasCompactSupport Y :=
    hk.of_isClosed_subset (isClosed_tsupport Y) (hsub.trans subset_closure)
  have he := (euclidean_punctured_firstVariation hl hb hh
    (fun y hy z hz => (hg y hy z hz).of_le (by decide)) hν hn hstat hs Y hY hsupp
    (hsub.trans (subset_closure.trans hw))).2
  have hz (x : E) (hx : x ∉ W) : firstVariationDensity G Y x (ν x) = 0 := by
    have h : Y =ᶠ[𝓝 x] fun _ => (0 : E) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsub h))
    rw [firstVariationDensity_eq_contraction, h.eq_of_nhds, h.fderiv_eq, map_zero,
      fderiv_const_apply]
    simp only [anisotropicContraction, zero_apply, inner_zero_right,
      Finset.sum_const_zero, mul_zero, sub_zero, add_zero]
  have hr : ((surfaceMeasure E).restrict S).restrict W = (surfaceMeasure E).restrict (S ∩ W) := by
    rw [Measure.restrict_restrict ho.measurableSet, inter_comm]
  rw [← hr]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hz).trans he

/-- Second derivative for any actual energy germ of an ambient C¹ flow.
The composed generators vanish wherever the generator vanishes. -/
theorem sv_window_secondVariation (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hstat : stationary (N := E) G S P₀)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ P₀)
    (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W)
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (he : ∀ t ∈ Ioo (-δ) δ, has_energy (N := E) G (Φ t '' S) W (e t)) :
    IntegrableOn (fun x => secondVariationDensity G Y x (ν x)) (S ∩ W) (surfaceMeasure E) ∧
    ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt e (d t) t) ∧
      HasDerivAt d (∫ x in S ∩ W, secondVariationDensity G Y x (ν x) ∂(surfaceMeasure E)) 0 := by
  obtain ⟨_, hm, _⟩ := variation_test.exists_has_energy hstat ho hk hw
  have hμ := punctured_area_lt_top_of_stationary hl hb hstat (closure W) hk hw
  rw [Measure.restrict_apply hk.measurableSet, inter_comm] at hμ
  have hμ' := lt_of_le_of_lt (measure_mono
    (inter_subset_inter (Subset.refl S) (subset_closure (s := W)))) hμ
  have hw' : closure W ⊆ B := hw.trans sdiff_subset
  obtain ⟨hφ, hj, heq⟩ := sv_cofactor_germ_on_window hh hs ho hk hw' hm hν hn hY hsub hδ h₀ hf he
  have hvar (t) (ht : t ∈ Ioo (-δ) δ) :
      (∫ x in S ∩ W, firstVariationDensity G (Y ∘ Φ t) x (ν x) ∂(surfaceMeasure E)) = 0 := by
    refine sv_window_first_variation hl hb hh hg hs hstat hν hn ho hk hw
      (hY.comp (hφ t ht)) (Subset.trans (closure_mono ?_) hsub)
    intro x hx hzero
    have ht' := variation_flow_fixed (contMDiff_vectorSpace_iff_contDiff.mpr hY) h₀ hf hzero ht
    exact hx ((congrArg Y ht').trans hzero)
  obtain ⟨hi, d, hd, hd'⟩ := cofactor_second_derivative hh hg hm hμ' hν
    (fun x hx => (hn x hx.1).1) hk hw' (inter_subset_right.trans subset_closure)
    hY hδ h₀ hf hφ hj hvar
  refine ⟨hi, d, ?_, hd'⟩
  filter_upwards [hd, heq.eventuallyEq_nhds] with _ ht ht'
  exact ht.congr_of_eventuallyEq ht'

end RemovableSingularityLean.LocalGeometry
