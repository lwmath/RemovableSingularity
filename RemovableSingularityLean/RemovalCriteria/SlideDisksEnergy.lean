/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.FlowRegularity
public import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith

/-!
# Energy existence for the completed surface

§2 and §3. Compactly supported C¹ fields have global
Euclidean flows. Use the inverse flow to transport the local equations
and the cofactor area formula to prove integrability of an actual
surface density on each deformed energy window.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory Bundle
open scoped ENNReal NNReal RealInnerProductSpace Manifold Bundle

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E)
local notation "B" => ball (0 : E) 1
local notation "J" => Ioo (-1 : ℝ) 1

variable {S W K : Set E} {x : E} {G : E → E → ℝ} {ν Y φ ψ : E → E}
variable {Φ : ℝ → E → E}

private theorem uniform_short_curves (hY : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y)
    (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ IsMIntegralCurveOn (I := I₃) γ Y J := by
  obtain ⟨M, hM⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hY.continuous_fderiv one_ne_zero)
  obtain ⟨N, hN⟩ := hk.exists_bound_of_continuous hY.continuous
  let L : ℝ≥0 := ⟨N, (norm_nonneg _).trans (hN 0)⟩
  let K : ℝ≥0 := ⟨M, (norm_nonneg _).trans (hM 0)⟩
  have hl : LipschitzWith K Y := lipschitzWith_of_nnNorm_fderiv_le
    (hY.differentiable one_ne_zero) (fun x => hM x)
  let t₀ : Icc (-1 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  have h : IsPicardLindelof (fun _ => Y) t₀ x L 0 L K := by
    refine ⟨fun _ _ => hl.lipschitzOnWith, fun _ _ => continuousOn_const,
      fun _ _ y _ => hN y, ?_⟩
    simp [t₀]
  obtain ⟨γ, h₀, hg⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨γ, h₀, fun t ht => ?_⟩
  have hd := (hg t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact (hasDerivAt_iff_hasFDerivAt.mp hd).hasMFDerivAt.hasMFDerivWithinAt

/-- A single flow through every initial point, with the negative times
providing true inverse maps. -/
theorem exists_complete_compact_field_flow (hY : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) :
    ∃ Φ : ℝ → E → E, Φ 0 = id ∧
      (∀ x, IsMIntegralCurve (I := I₃) (fun t => Φ t x) Y) ∧
      ∀ t, Function.LeftInverse (Φ (-t)) (Φ t) := by
  have hY' := contMDiff_vectorSpace_iff_contDiff.mpr hY
  choose γ hg hγ using exists_isMIntegralCurve_of_isMIntegralCurveOn hY' zero_lt_one
    (uniform_short_curves hY hk)
  refine ⟨fun t x => γ x t, funext hg, hγ, ?_⟩
  intro t x
  have he := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    hY' (hγ (γ x t)) ((hγ x).comp_add t) (by simp [hg])
  simpa only [Function.comp_apply, neg_add_cancel, hg] using congrFun he (-t)

private theorem push_defining_function (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hl : Function.LeftInverse ψ φ) (hr : Function.RightInverse ψ φ)
    {f : E → ℝ} (hf : defines_surface_at 1 f S x) :
    defines_surface_at 1 (f ∘ ψ) (φ '' S) (φ x) := by
  have hc : ContDiffAt ℝ 1 f (ψ (φ x)) := by
    rw [hl x]
    exact contMDiffAt_iff_contDiffAt.mp hf.1
  have hd := hc.comp (φ x) hψ.contDiffAt
  refine ⟨contMDiffAt_iff_contDiffAt.mpr hd, ?_, ?_⟩
  · intro h
    rw [mfderiv_eq_fderiv] at h
    have hz : fderiv ℝ (f ∘ ψ) (φ x) = 0 := by
      ext v
      exact DFunLike.congr_fun h v
    have he : (f ∘ ψ) ∘ φ = f := funext fun y => congrArg f (hl y)
    have hcomp := fderiv_comp x (hd.differentiableAt one_ne_zero)
      (hφ.differentiable one_ne_zero x)
    rw [he, hz, ContinuousLinearMap.zero_comp] at hcomp
    apply hf.2.1
    rw [mfderiv_eq_fderiv, hcomp]
    ext v
    rfl
  · have ht : Tendsto ψ (𝓝 (φ x)) (𝓝 x) := by
      simpa only [hl x] using hψ.continuous.tendsto (φ x)
    filter_upwards [ht.eventually hf.2.2] with z hz
    rw [Function.comp_apply, ← hz]
    exact ⟨fun ⟨y, hy, he⟩ => by rw [← he, hl y]; exact hy,
      fun hy => ⟨ψ z, hy, hr z⟩⟩

private theorem integrable_transformed_compact {F : E × E → ℝ}
    (hm : MeasurableSet S) (hμ : surfaceMeasure E S < ∞) (hν : Measurable ν)
    (hn : ∀ x ∈ S, ‖ν x‖ = 1) (hk : IsCompact K) (hs : S ⊆ K)
    (hF : ContinuousOn F (K ×ˢ sphere (0 : E) 1)) :
    IntegrableOn (fun x => F (x, ν x)) S (surfaceMeasure E) := by
  classical
  let C := K ×ˢ sphere (0 : E) 1
  have hc : IsCompact C := hk.prod (isCompact_sphere _ _)
  have hp (x) (hx : x ∈ S) : (x, ν x) ∈ C :=
    ⟨hs hx, by simpa only [mem_sphere, dist_zero_right] using hn x hx⟩
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hF
  have hmeas := (hF.measurable_piecewise (g := fun _ => 0) continuousOn_const
    hc.measurableSet).comp (measurable_id.prodMk hν)
  have hae : AEStronglyMeasurable (fun x => F (x, ν x)) ((surfaceMeasure E).restrict S) := by
    refine hmeas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    exact piecewise_eq_of_mem _ _ _ (hp _ hx)
  refine IntegrableOn.of_bound hμ hae M ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  exact hM _ (hp _ hx)

private theorem transformed_cofactor_continuous
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry G) (y, z))
    (hφ : ContDiff ℝ 1 φ)
    (ha : ∀ x ∈ K, φ x ∈ B ∧ (spatialMatrix (fderiv ℝ φ x)).det ≠ 0) :
    ContinuousOn (fun p : E × E => G (φ p.1) (cofactorNormal (fderiv ℝ φ p.1) p.2))
      (K ×ˢ sphere (0 : E) 1) := by
  let F := fun p : E × E => (φ p.1, cofactorNormal (fderiv ℝ φ p.1) p.2)
  let Z := fun p : E × E => (fderiv ℝ φ p.1, p.2)
  have hZ : Continuous Z :=
    ((hφ.continuous_fderiv one_ne_zero).comp continuous_fst).prodMk continuous_snd
  have hn := contDiff_cofactorNormal.continuous.comp (f := Z) hZ
  have hF : Continuous F := (hφ.continuous.comp continuous_fst).prodMk hn
  intro p hp
  have hu : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
  have hh : ContDiffAt ℝ 1 (Function.uncurry G) (F p) :=
    hg _ (ha _ hp.1).1 _ (cofactorNormal_ne_zero (ha _ hp.1).2 hu)
  exact (hh.continuousAt.comp (f := F) hF.continuousAt).continuousWithinAt

/-- The area-weighted formula for an actual image density also gives its
integrability. Neither a continuous global normal nor an energy hypothesis
for the deformed surface is required. -/
theorem has_energy_cofactor_image
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (ho : IsOpen W) (hk : IsCompact (closure W))
    (hm : MeasurableSet (S ∩ W)) (hμ : surfaceMeasure E (S ∩ W) < ∞)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hl : Function.LeftInverse ψ φ) (hr : Function.RightInverse ψ φ)
    (ha : ∀ x ∈ closure W, φ x ∈ B ∧ (spatialMatrix (fderiv ℝ φ x)).det ≠ 0)
    (hw : (φ '' S) ∩ W = φ '' (S ∩ W)) :
    has_energy (N := E) G (φ '' S) W
      (∫ x in S ∩ W, G (φ x) (cofactorNormal (fderiv ℝ φ x) (ν x)) ∂(surfaceMeasure E)) := by
  classical
  have hd (y : E) (hy : y ∈ φ '' S ∩ W) :
      ∃ b : ℝ, surface_density (N := E) G (φ '' S) y b := by
    obtain ⟨x, hx, rfl⟩ := hy.1
    obtain ⟨f, hf, hf', he⟩ := hs x hx
    have hg' := push_defining_function hφ hψ hl hr
      (show defines_surface_at 1 f S x from ⟨hf.of_le (by norm_num), hf', he⟩)
    obtain ⟨n, hn', ho'⟩ := hg'.exists_unit_normal
    exact ⟨G (φ x) n, mem_image_of_mem _ hx, _, n, hg', hn', fun v => (ho' v).mp, rfl⟩
  choose! d hd' using hd
  have hi := hl.injective
  have hem := hφ.continuous.measurableEmbedding hi
  have harea := cofactor_area_of_embedded hs ho hν hn hφ hi
    (fun _ hx => (ha _ (subset_closure hx.2)).2)
  have he (x) (hx : x ∈ S ∩ W) :
      G (φ x) (cofactorNormal (fderiv ℝ φ x) (ν x)) =
        (cofactorJacobian φ ν x).toReal • (d ∘ φ) x := by
    have hx' : φ x ∈ φ '' S ∩ W := hw.symm ▸ mem_image_of_mem φ hx
    obtain ⟨hb, ha'⟩ := ha _ (subset_closure hx.2)
    rw [cofactorJacobian, ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]
    exact cofactor_surface_density hx.1 (hn _ hx.1) hi hφ.contDiffAt ha' (hh _ hb) (hd' _ hx')
  have hid : IntegrableOn d (φ '' S ∩ W) (surfaceMeasure E) := by
    rw [hw, IntegrableOn, ← harea, hem.integrable_map_iff,
      integrable_withDensity_iff_integrable_smul' (measurable_cofactorJacobian hφ hν)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact (integrable_transformed_compact hm hμ hν (fun _ hx => (hn _ hx.1).1)
      hk (inter_subset_right.trans subset_closure)
      (transformed_cofactor_continuous hg hφ ha)).congr_fun he hm
  have hmi : MeasurableSet (φ '' S ∩ W) := hw.symm ▸ hem.measurableSet_image' hm
  have hj : has_energy (N := E) G (φ '' S) W
      (∫ x in φ '' S ∩ W, d x ∂(surfaceMeasure E)) := ⟨hmi, d, hid, hd', rfl⟩
  rwa [← cofactor_energy_integral hh hm hν (fun _ hx => hn _ hx.1)
    hi hφ (fun _ hx => ha _ (subset_closure hx)) hw harea hj]

private theorem flow_spatial_data
    (hc : ContDiffOn ℝ 1 (Function.uncurry Φ) (J ×ˢ univ)) :
    (∀ t ∈ J, ContDiff ℝ 1 (Φ t)) ∧
    ContinuousOn (fun p : ℝ × E => (Φ p.1 p.2, fderiv ℝ (Φ p.1) p.2)) (J ×ˢ univ) := by
  have ha (p : ℝ × E) (hp : p.1 ∈ J) : ContDiffAt ℝ 1 (Function.uncurry Φ) p :=
    hc.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  refine ⟨fun t ht => contDiff_iff_contDiffAt.mpr fun x =>
    (ha (t,x) ht).comp (f := fun z => (t,z)) x
      (contDiffAt_const.prodMk contDiffAt_id), hc.continuousOn.prodMk ?_⟩
  intro p hp
  have hf : ContDiffAt ℝ 1 (Function.uncurry fun q : ℝ × E => Φ q.1) (p, p.2) :=
    (ha p hp.1).comp (f := fun q : (ℝ × E) × E => (q.1.1, q.2)) (p, p.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hf.fderiv (m := 0) contDiffAt_snd (by norm_num)).continuousAt.continuousWithinAt

private theorem localized_zero_variation (ho : IsOpen W) (hsub : tsupport Y ⊆ W)
    (hz : (∫ x, firstVariationDensity G Y x (ν x) ∂((surfaceMeasure E).restrict S)) = 0) :
    (∫ x in S ∩ W, firstVariationDensity G Y x (ν x) ∂(surfaceMeasure E)) = 0 := by
  have he (x : E) (hx : x ∉ W) : firstVariationDensity G Y x (ν x) = 0 := by
    have h : Y =ᶠ[𝓝 x] fun _ => (0 : E) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsub h))
    rw [firstVariationDensity_eq_contraction, h.eq_of_nhds, h.fderiv_eq, map_zero,
      fderiv_const_apply]
    simp only [anisotropicContraction, zero_apply, inner_zero_right,
      Finset.sum_const_zero, mul_zero, sub_zero, add_zero]
  rw [inter_comm, ← Measure.restrict_restrict ho.measurableSet,
    setIntegral_eq_integral_of_forall_compl_eq_zero he, hz]

/-- The weak first variation implies the localized stationarity test
in the unit ball, including a common time interval for all trajectories
and the actual normalized Hausdorff energies of the deformed surfaces. -/
theorem stationary_of_euclidean_firstVariation
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry G) (y, z))
    (hs : embedded_surface S)
    (hm : ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ B →
      MeasurableSet (S ∩ W) ∧ surfaceMeasure E (S ∩ W) < ∞)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (hvar : ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y → tsupport Y ⊆ B →
      (∫ x, firstVariationDensity G Y x (ν x) ∂((surfaceMeasure E).restrict S)) = 0) :
    stationary (N := E) G S B := by
  intro X hX W ho hk hb hsub
  let Y : E → E := X
  have hc : ContDiff ℝ 1 Y := contMDiff_vectorSpace_iff_contDiff.mp hX
  have hsub' : tsupport Y ⊆ W := hsub
  have hY : HasCompactSupport Y :=
    hk.of_isClosed_subset (isClosed_tsupport Y) (hsub'.trans subset_closure)
  obtain ⟨Φ, h₀, hf, hinv⟩ := exists_complete_compact_field_flow hc hY
  have hfun (x) : IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y J :=
    (hf x).isMIntegralCurveOn J
  obtain ⟨hφ, hj⟩ := flow_spatial_data
    (euclideanFlowRegularity_of_contDiff hc hY 1 Φ zero_lt_one h₀ hfun)
  have hv := hasDerivAt_spatial_flow hc zero_lt_one h₀ hfun hφ hj
  have hj' := hj.mono (prod_mono (Subset.refl _) (subset_univ (closure W)))
  obtain ⟨hmW, hμ⟩ := hm _ ho hk hb
  obtain ⟨_, hder⟩ := hasDerivAt_integral_cofactorDensity hh hg hmW hμ hν
    (fun x hx => (hn x hx.1).1) hk hb (inter_subset_right.trans subset_closure)
    hc zero_lt_one h₀ hfun hj' (fun x _ => hv x)
  have hz := hvar Y hc hY (hsub'.trans (subset_closure.trans hb))
  rw [localized_zero_variation ho hsub' hz] at hder
  obtain ⟨r, hr, hri, hreg⟩ := exists_regular_flow_interval h₀ zero_lt_one hk hb hj'
  refine ⟨r, Φ, _, hr, h₀,
    fun x => (hf x).isMIntegralCurveOn _, ?_, hder⟩
  intro t ht
  have ht' := hri (Ioo_subset_Icc_self ht)
  have ht'' : -t ∈ J := ⟨neg_lt_neg ht'.2, neg_lt.mp ht'.1⟩
  have hrev : Function.RightInverse (Φ (-t)) (Φ t) := by
    simpa only [neg_neg] using (hinv (-t)).rightInverse
  exact has_energy_cofactor_image hh hg hs ho hk hmW hμ hν hn (hφ _ ht') (hφ _ ht'')
    (hinv t) hrev (hreg t (Ioo_subset_Icc_self ht))
    (variation_flow_inter hX h₀ hfun hsub ht')

end RemovableSingularityLean.RemovalCriteria
