/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideDisksSecond
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Stability and the quadratic form for ambient deformations

§2 and §3. For an embedded stationary surface the second
derivative of every measured energy germ is the same integral of the
cofactor Hessian. Thus nonnegativity on ambient fields is equivalent to
stability for the actual localized flow energies.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory
open scoped ENNReal RealInnerProductSpace Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "B" => ball (0 : E) 1
local notation "I₃" => 𝓘(ℝ, E)

variable {S W V : Set E} {G : E → E → ℝ} {ν Y : E → E}
variable {δ l : ℝ} {Φ : ℝ → E → E} {e : ℝ → ℝ}

/-- Local stationarity includes existence of an energy at time zero. -/
theorem area_finite_of_euclidean_stationary (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hstat : stationary (N := E) G S B) (ho : IsOpen W)
    (hk : IsCompact (closure W)) (hw : closure W ⊆ B) :
    MeasurableSet (S ∩ W) ∧ surfaceMeasure E (S ∩ W) < ∞ := by
  obtain ⟨_, hm, d, hi, hd, _⟩ := variation_test.exists_has_energy hstat ho hk hw
  have hc : IntegrableOn (fun _ => l) (S ∩ W) (surfaceMeasure E) := by
    refine Integrable.mono' hi aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hl.le]
    obtain ⟨_, _, m, _, hn, _, hdm⟩ := hd _ hx
    rw [hdm]
    rw [norm_tangentSpace_vectorSpace] at hn
    exact hb x (hw (subset_closure hx.2)) m hn
  exact ⟨hm, ((integrableOn_const_iff (C := l)).mp hc).resolve_left (eNorm_ne_zero.mpr hl.ne')⟩

private theorem cofactor_germ_on_window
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

private theorem window_firstVariation (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hstat : stationary (N := E) G S B)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ B)
    (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W) :
    (∫ x in S ∩ W, firstVariationDensity G Y x (ν x) ∂(surfaceMeasure E)) = 0 := by
  obtain ⟨hm, hμ⟩ := area_finite_of_euclidean_stationary hl hb hstat ho hk hw
  obtain ⟨δ, Φ, e, hδ, h₀, hf, he, hd⟩ := hstat Y
    (contMDiff_vectorSpace_iff_contDiff.mpr hY) W ho hk hw hsub
  obtain ⟨hφ, hj, heq⟩ := cofactor_germ_on_window hh hs ho hk hw hm hν hn hY hsub hδ h₀ hf he
  have hv := hasDerivAt_spatial_flow hY hδ h₀ hf hφ hj
  have hj' := hj.mono (prod_mono (Subset.refl _) (subset_univ (closure W)))
  obtain ⟨_, hder⟩ := hasDerivAt_integral_cofactorDensity hh
    (fun y hy z hz => (hg y hy z hz).of_le (by norm_num)) hm hμ hν
    (fun x hx => (hn x hx.1).1) hk hw (inter_subset_right.trans subset_closure)
    hY hδ h₀ hf hj' (fun x _ => hv x)
  exact (hder.congr_of_eventuallyEq heq).unique hd

/-- Second derivative for any actual energy germ of an ambient C¹ flow.
The composed generators vanish wherever the generator vanishes. -/
theorem window_secondVariation (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hstat : stationary (N := E) G S B)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ B)
    (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W)
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (he : ∀ t ∈ Ioo (-δ) δ, has_energy (N := E) G (Φ t '' S) W (e t)) :
    IntegrableOn (fun x => secondVariationDensity G Y x (ν x)) (S ∩ W) (surfaceMeasure E) ∧
    ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt e (d t) t) ∧
      HasDerivAt d (∫ x in S ∩ W, secondVariationDensity G Y x (ν x) ∂(surfaceMeasure E)) 0 := by
  obtain ⟨hm, hμ⟩ := area_finite_of_euclidean_stationary hl hb hstat ho hk hw
  obtain ⟨hφ, hj, heq⟩ := cofactor_germ_on_window hh hs ho hk hw hm hν hn hY hsub hδ h₀ hf he
  have hvar (t) (ht : t ∈ Ioo (-δ) δ) :
      (∫ x in S ∩ W, firstVariationDensity G (Y ∘ Φ t) x (ν x) ∂(surfaceMeasure E)) = 0 := by
    refine window_firstVariation hl hb hh hg hs hstat hν hn ho hk hw
      (hY.comp (hφ t ht)) (Subset.trans (closure_mono ?_) hsub)
    intro x hx hzero
    have ht' := variation_flow_fixed (contMDiff_vectorSpace_iff_contDiff.mpr hY) h₀ hf hzero ht
    exact hx ((congrArg Y ht').trans hzero)
  obtain ⟨hi, d, hd, hd'⟩ := cofactor_second_derivative hh hg hm hμ hν
    (fun x hx => (hn x hx.1).1) hk hw (inter_subset_right.trans subset_closure)
    hY hδ h₀ hf hφ hj hvar
  refine ⟨hi, d, ?_, hd'⟩
  filter_upwards [hd, heq.eventuallyEq_nhds] with _ ht ht'
  exact ht.congr_of_eventuallyEq ht'

/-- The window quadratic forms give exactly the localized stability test.
The ambient field is only C¹ and the energy window may extend beyond
a coordinate neighborhood for a normal field on the surface. -/
theorem stable_iff_window_secondVariation (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hstat : stationary (N := E) G S B)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (hv : V ⊆ B) :
    stable (N := E) G S V ↔
      ∀ Y : E → E, ContDiff ℝ 1 Y →
      ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ V → tsupport Y ⊆ W →
        0 ≤ ∫ x in S ∩ W, secondVariationDensity G Y x (ν x) ∂(surfaceMeasure E) := by
  constructor
  · intro hstab Y hY W ho hk hw hsub
    obtain ⟨δ, Φ, e, hδ, h₀, hf, he, d, a, ha, hd, hd'⟩ := hstab Y
      (contMDiff_vectorSpace_iff_contDiff.mpr hY) W ho hk hw hsub
    obtain ⟨_, D, hD, hD'⟩ := window_secondVariation hl hb hh hg hs hstat hν hn ho hk
      (hw.trans hv) hY hsub hδ h₀ hf he
    have heq : D =ᶠ[𝓝 0] d := by
      filter_upwards [hd, hD] with _ ht ht'
      exact ht'.unique ht
    rwa [hD'.unique (hd'.congr_of_eventuallyEq heq)]
  · intro hpos X hX W ho hk hw hsub
    let Y : E → E := X
    have hY : ContDiff ℝ 1 Y := contMDiff_vectorSpace_iff_contDiff.mp hX
    obtain ⟨δ, Φ, e, hδ, h₀, hf, he, _⟩ := hstat X hX W ho hk (hw.trans hv) hsub
    obtain ⟨_, D, hD, hD'⟩ := window_secondVariation hl hb hh hg hs hstat hν hn ho hk
      (hw.trans hv) hY hsub hδ h₀ hf he
    exact ⟨δ, Φ, e, hδ, h₀, hf, he, D, _, hpos Y hY W ho hk hw hsub, hD, hD'⟩

end RemovableSingularityLean.RemovalCriteria
