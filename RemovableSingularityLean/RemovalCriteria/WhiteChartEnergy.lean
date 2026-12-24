/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartEnergy
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.NormNum

/-!
# Recovering the manifold energy from chart coordinates

Pull a regular defining equation back through the chart. The area formula
then transfers integrability in the reverse direction and the evenness of
the integrand identifies the two choices of chart density.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Bundle Set Filter Manifold MeasureTheory LocalGeometry
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)

private theorem chart_energy_pullback {N : Type*} [EMetricSpace N] [MeasurableSpace N]
    [BorelSpace N] {e : OpenPartialHomeomorph N E3} {A : Set E3} {J D : E3 → ℝ} {d : N → ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet (e.symm '' A)) (ht : A ⊆ e.target)
    (hpos : ∀ y ∈ A, 0 < J y) (hc : ContinuousOn J A) (hD : ContinuousOn D A)
    (heq : ∀ y ∈ A, D y = J y * d (e.symm y))
    (hm : Measure.map e ((surfaceMeasure N).restrict (e.symm '' A)) =
      ((surfaceMeasure E3).restrict A).withDensity (fun y => ENNReal.ofReal (J y)))
    (hi : IntegrableOn D A (surfaceMeasure E3)) :
    IntegrableOn d (e.symm '' A) (surfaceMeasure N) ∧
      (∫ y in A, D y ∂surfaceMeasure E3) = ∫ x in e.symm '' A, d x ∂surfaceMeasure N := by
  let μ := (surfaceMeasure N).restrict (e.symm '' A)
  let ν := (surfaceMeasure E3).restrict A
  let f := fun y => ENNReal.ofReal (J y)
  have hs : e.symm '' A ⊆ e.source := image_subset_iff.mpr (ht.trans e.symm.mapsTo)
  have he : AEMeasurable e μ := (e.continuousOn.mono hs).aemeasurable hB
  have hg : Integrable (d ∘ e.symm) (Measure.map e μ) := by
    have hf : AEMeasurable f ν := (hc.aemeasurable hA).ennreal_ofReal
    have hfin : ∀ᵐ y ∂ν, f y < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [show Measure.map e μ = ν.withDensity f from hm,
      integrable_withDensity_iff_integrable_smul₀' hf hfin]
    refine Integrable.congr hi ?_
    filter_upwards [ae_restrict_mem (μ := surfaceMeasure E3) hA] with y hy
    rw [heq y hy, smul_eq_mul, show (f y).toReal = J y from ENNReal.toReal_ofReal (hpos y hy).le]
    rfl
  have hd : IntegrableOn d (e.symm '' A) (surfaceMeasure N) := by
    refine (hg.comp_aemeasurable he).congr ?_
    filter_upwards [ae_restrict_mem (μ := surfaceMeasure N) hB] with x hx
    exact congrArg d (e.left_inv (hs hx))
  exact ⟨hd, (chart_integral_transfer hA ht hpos hc hD heq hm hd).2⟩

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]

private theorem chart_equation_pullback {e : OpenPartialHomeomorph N E3} {T : Set N}
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    {x : N} (hx : x ∈ e.source) {f : E3 → ℝ}
    (hf : defines_surface_at 1 f (e '' (T ∩ e.source)) (e x)) :
    defines_surface_at 1 (f ∘ e) T x := by
  have hc := he.contMDiffAt (e.open_source.mem_nhds hx)
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨he.mdifferentiableOn (by simp), hs.mdifferentiableOn (by simp)⟩
  refine ⟨hf.1.comp x (hc.of_le (by simp)), ?_, ?_⟩
  · intro h
    apply hf.2.1
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := hd.mfderiv_surjective hx w
    rw [← mfderiv_comp_apply x (hf.1.mdifferentiableAt (by norm_num))
      (hd.mdifferentiableAt hx) v, h]
    rfl
  · filter_upwards [e.open_source.mem_nhds hx, hc.continuousAt.eventually hf.2.2] with z hz h
    rw [Function.comp_apply, ← h]
    refine ⟨fun hzt => ⟨z, ⟨hzt, hz⟩, rfl⟩, ?_⟩
    rintro ⟨w, hw, hwz⟩
    exact (e.injOn hw.2 hz hwz) ▸ hw.1

variable [IsManifold I₃ ∞ N] [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

private theorem chart_energy_density_unique {A : Set E3} {y : E3} {a b : ℝ}
    (hG : elliptic_integrand G)
    (ha : surface_density (fun z v => chartIntegrand e G (z, v)) A y a)
    (hb : surface_density (fun z v => chartIntegrand e G (z, v)) A y b) : a = b := by
  obtain ⟨hy, f, ν, hf, hn, ho, rfl⟩ := ha
  obtain ⟨_, g, η, hg, hm, ho', rfl⟩ := hb
  rcases hf.normal_eq_or_eq_neg hg hy hn hm ho ho' with rfl | rfl
  · rfl
  · have heven (n : E3) : chartIntegrand e G (y, n) = chartIntegrand e G (y, -n) := by
      simp only [chartIntegrand, map_neg, hG.map_neg]
    exact heven ν

variable [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N] {T : Set N} {W : Set E3}

/-- Recover the energy and its integrable density on a manifold window from the chart. -/
theorem white_chart_energy {a : ℝ}
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) (hw : W ⊆ e.target) (hm : MeasurableSet W)
    (ha : has_energy (fun y v => chartIntegrand e G (y, v)) (e '' (T ∩ e.source)) W a) :
    has_energy G T (e.symm '' W) a := by
  classical
  let A := e '' (T ∩ e.source)
  obtain ⟨hA, D, hi, hsurf, ha⟩ := ha
  have ht : A ∩ W ⊆ e.target := inter_subset_right.trans hw
  have hB : MeasurableSet (e.symm '' (A ∩ W)) := by
    have hme := (e.symm.continuousOn.mono hw).measurableEmbedding hm (e.symm.injOn.mono hw)
    have h := hme.measurableSet_image'
      (hA.preimage (measurable_subtype_coe : Measurable (Subtype.val : W → E3)))
    rwa [Set.image_domRestrict, inter_eq_self_of_subset_left inter_subset_right] at h
  have hset : e.symm '' (A ∩ W) = T ∩ e.symm '' W := by
    rw [e.symm_image_eq_source_inter_preimage ht, e.symm_image_eq_source_inter_preimage hw]
    ext x
    constructor
    · rintro ⟨hx, ⟨z, hz, hzx⟩, hwx⟩
      exact ⟨(e.injOn hz.2 hx hzx) ▸ hz.1, hx, hwx⟩
    · rintro ⟨hx, hxs, hwx⟩
      exact ⟨hxs, ⟨x, ⟨hx, hxs⟩, rfl⟩, hwx⟩
  have hex (x) (hx : x ∈ T ∩ e.symm '' W) : ∃ b, surface_density G T x b := by
    obtain ⟨hxt, hxw⟩ := hx
    rw [e.symm_image_eq_source_inter_preimage hw] at hxw
    obtain ⟨_, f, _, hf, _⟩ := hsurf (e x) ⟨⟨x, ⟨hxt, hxw.1⟩, rfl⟩, hxw.2⟩
    have hg := chart_equation_pullback he hs hxw.1 hf
    obtain ⟨ν, hn, ho⟩ := hg.exists_unit_normal
    exact ⟨G x ν, hxt, f ∘ e, ν, hg, hn, fun v => (ho v).mp, rfl⟩
  choose! d hd using hex
  obtain ⟨n, D', hn, hD', hJ⟩ := exists_chart_density he hs hG hw hd
  have hmatch : EqOn D D' (A ∩ W) :=
    fun y hy => chart_energy_density_unique hG (hsurf y hy) (hn y hy).2.1
  let J := fun y => chartWeight e y * ‖chartNormal e y (n y)‖
  have hpos (y) (hy : y ∈ A ∩ W) : 0 < J y := by
    refine mul_pos (chartWeight_pos he hs (ht hy)) (norm_pos_iff.mpr fun h => ?_)
    exact norm_ne_zero_iff.mp ((hn _ hy).1.trans_ne one_ne_zero)
      ((chartNormal_bijective he hs (ht hy)).1 (h.trans (map_zero _).symm))
  have hmap : Measure.map e ((surfaceMeasure N).restrict (e.symm '' (A ∩ W))) =
      ((surfaceMeasure E3).restrict (A ∩ W)).withDensity (fun y => ENNReal.ofReal (J y)) := by
    apply chart_measure_map hA ht hpos hJ
    intro K hK y hy
    obtain ⟨hny, _, _, f, hf, hD⟩ := hn y hy
    obtain ⟨U, hu, hyu, harea⟩ := chart_area_local he hs (ht hy) hny hf hD hK
    exact ⟨U, hu, hyu, fun s _ hs' => harea s (fun _ h => ⟨(hs' h).1.1, (hs' h).2⟩)⟩
  obtain ⟨hdi, hval⟩ := chart_energy_pullback (d := d) hA hB ht hpos hJ (hD'.congr hmatch)
    (fun y hy => (hmatch hy).trans (hn y hy).2.2.1) hmap hi
  rw [hset] at hB hdi hval
  exact ⟨hB, d, hdi, hd, ha.trans hval⟩

end RemovableSingularityLean.RemovalCriteria
