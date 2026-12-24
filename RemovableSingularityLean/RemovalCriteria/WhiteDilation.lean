/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
public import RemovableSingularityLean.LocalGeometry.ChartDilationFlow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.NormNum

/-!
# Curvature under dilation in the proof of White's criterion

§3. Under the parametrization `y ↦ p + ℓ • y`, each tangential
derivative of a local unit normal acquires a factor ℓ. This exactly
cancels the area factor in the integral of squared curvature.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory FiniteGenus LocalGeometry
open scoped ENNReal NNReal RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {S : Set E3} {p x : E3} {ℓ : ℝ} {f : E3 → ℝ}

local notation "A" => (fun y : E3 => p + ℓ • y)

private theorem dilation_deriv (p : E3) (ℓ : ℝ) (x : E3) :
    HasFDerivAt (fun y : E3 => p + ℓ • y) (ℓ • ContinuousLinearMap.id ℝ E3) x :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ℓ).const_add p

private theorem dilation_ker (hℓ : 0 < ℓ) (hf : defines_surface_at 2 f S (A x))
    (v : E3) (hv : fderiv ℝ (f ∘ A) x v = 0) : fderiv ℝ f (A x) v = 0 := by
  have hd : ContDiffAt ℝ 2 f (A x) := hf.1.contDiffAt
  rw [((hd.differentiableAt (by norm_num)).hasFDerivAt.comp x
    (dilation_deriv p ℓ x)).fderiv, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left hℓ.ne'

private theorem dilation_equation (hℓ : 0 < ℓ) (hf : defines_surface_at 2 f S (A x)) :
    defines_surface_at 2 (f ∘ A) (A ⁻¹' S) x := by
  have hc : ContDiffAt ℝ 2 A x := contDiffAt_const.add (contDiffAt_id.const_smul ℓ)
  have hd : ContDiffAt ℝ 2 f (A x) := hf.1.contDiffAt
  refine ⟨(hd.comp x hc).contMDiffAt, ?_, hc.continuousAt.eventually hf.2.2⟩
  intro hz
  apply hf.2.1
  rw [mfderiv_eq_fderiv] at hz ⊢
  ext v
  exact dilation_ker hℓ hf v (DFunLike.congr_fun hz v)

theorem embedded_surface_dilation (hℓ : 0 < ℓ) (hs : embedded_surface S) :
    embedded_surface (A ⁻¹' S) := by
  intro y hy
  obtain ⟨g, hg⟩ := hs (A y) hy
  exact ⟨g ∘ A, dilation_equation hℓ hg⟩

private theorem curvature_sq_of_normal {d : E3 → E3} {D : E3 →L[ℝ] E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hf : defines_surface_at 2 f S x)
    (hd : HasFDerivAt d D x)
    (hn : ∀ᶠ y in 𝓝 x, ‖d y‖ = 1 ∧ ∀ v, fderiv ℝ f y v = 0 → ⟪d y, v⟫ = 0) :
    gapBaseCurvature S x ^ 2 = ∑ j, ‖D (b₃ j - ⟪d x, b₃ j⟫ • d x)‖ ^ 2 := by
  obtain ⟨n, φ, h⟩ := exists_normal_chart hs hx
  obtain ⟨ν, _, hv, hu, ht⟩ := h.oriented_normal hs
  have hv' := hv.differentiableAt one_ne_zero
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [h.gapBaseCurvature_sq hs hu.self_of_nhds hv' ht b]
  refine h.sum_normalMatrix_sq hu.self_of_nhds hv' ht ?_ hd.hasFDerivWithinAt b
  have hl : Tendsto φ (𝓝 0) (𝓝 x) := h.2.1 ▸ h.2.2.1.continuousAt
  have hc : ContDiffAt ℝ 2 f x := hf.1.contDiffAt
  have he : f ∘ φ =ᶠ[𝓝 0] fun _ => 0 :=
    ((hl.eventually hf.2.2).and h.2.2.2.1).mono fun _ hz => hz.1.mp hz.2
  filter_upwards [he.fderiv (𝕜 := ℝ), hl.eventually hn,
    hl.eventually (hc.eventually (by norm_num)), h.2.2.1.eventually (by norm_num)]
      with a ha ha' hfa hda
  refine ⟨ha'.1, fun v => ha'.2 _ ?_⟩
  rw [fderiv_comp _ (hfa.differentiableAt (by norm_num))
    (hda.differentiableAt (by norm_num)), fderiv_const_apply] at ha
  exact DFunLike.congr_fun ha v

/-- Curvature is evaluated on the actual dilated surface, with no global
orientation or compatibility of the selected local equations required. -/
theorem gapBaseCurvature_dilation (hℓ : 0 < ℓ) (hs : embedded_surface S)
    (hx : A x ∈ S) :
    gapBaseCurvature (A ⁻¹' S) x = ℓ * gapBaseCurvature S (A x) := by
  obtain ⟨g, hg⟩ := hs (A x) hx
  have hn := gap_local_normal_eventually hg
  have hd := (hn.self_of_nhds.1.differentiableAt one_ne_zero).hasFDerivAt
  have he := curvature_sq_of_normal hs hx hg hd
    (hn.mono fun _ hy => ⟨hy.2.1, fun v => (hy.2.2.2 v).mp⟩)
  have he' := curvature_sq_of_normal (embedded_surface_dilation (p := p) hℓ hs) hx
    (dilation_equation hℓ hg) (hd.comp x (dilation_deriv p ℓ x)) (by
      filter_upwards [(dilation_deriv p ℓ x).continuousAt.eventually hn] with y hy
      exact ⟨hy.2.1, fun v hv => (hy.2.2.2 v).mp (dilation_ker hℓ hy.2.2.1 v hv)⟩)
  apply (sq_eq_sq₀ (gapBaseCurvature_nonneg _ _)
    (mul_nonneg hℓ.le (gapBaseCurvature_nonneg _ _))).mp
  rw [he', mul_pow, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, norm_smul, Real.norm_of_nonneg hℓ.le, mul_pow]
  rfl

local notation "μ" => (surfaceMeasure E3)

/-- Conversion from the raw Hausdorff integrability proved by the area
formula to the area normalization of the variational problem. -/
theorem integrableOn_surfaceMeasure_iff {g : E3 → ℝ} {T : Set E3} :
    IntegrableOn g T μ ↔ IntegrableOn g T μH[2] := by
  rw [IntegrableOn, IntegrableOn, surfaceMeasure, Measure.restrict_smul,
    integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (div_pos Real.pi_pos
      (by norm_num : (0 : ℝ) < 4))) ENNReal.ofReal_ne_top]

/-- The area and squared-curvature factors cancel on every measurable
part of the dilated surface, with area normalized by π/4. -/
theorem integral_curvature_sq_dilation {T : Set E3}
    (hℓ : 0 < ℓ) (hs : embedded_surface S) (ht : T ⊆ A ⁻¹' S)
    (hm : MeasurableSet T)
    (hi : IntegrableOn (fun z => gapBaseCurvature S z ^ 2) (A '' T) μ) :
    IntegrableOn (fun y => gapBaseCurvature (A ⁻¹' S) y ^ 2) T μ ∧
      (∫ y in T, gapBaseCurvature (A ⁻¹' S) y ^ 2 ∂μ) =
      ∫ z in A '' T, gapBaseCurvature S z ^ 2 ∂μ := by
  have ha : MeasurableEmbedding A :=
    ((Homeomorph.smulOfNeZero ℓ hℓ.ne').trans (Homeomorph.addLeft p)).measurableEmbedding
  have hμ : (surfaceMeasure E3).restrict (A '' T) = ENNReal.ofReal (ℓ ^ 2) • Measure.map A ((surfaceMeasure E3).restrict T) := by
    ext s hsm
    rw [Measure.restrict_apply hsm, smul_apply, Measure.map_apply ha.measurable hsm,
      Measure.restrict_apply (ha.measurable hsm), ← Set.image_preimage_inter]
    exact surfaceMeasure_chart_dilation p hℓ _
  have he : EqOn (fun y => gapBaseCurvature (A ⁻¹' S) y ^ 2)
      (fun y => ℓ ^ 2 * gapBaseCurvature S (A y) ^ 2) T := by
    intro y hy
    dsimp only
    rw [gapBaseCurvature_dilation hℓ hs (ht hy), mul_pow]
  constructor
  · unfold IntegrableOn at hi
    rw [hμ] at hi
    have hi' := ha.integrable_map_iff.mp
      ((integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hℓ 2))
        ENNReal.ofReal_ne_top).mp hi)
    exact IntegrableOn.congr_fun (hi'.const_mul (ℓ ^ 2)) he.symm hm
  · rw [setIntegral_congr_fun hm he, integral_const_mul, hμ, integral_smul_measure,
      ha.integral_map, ENNReal.toReal_ofReal (sq_nonneg ℓ), smul_eq_mul]

variable {G : E3 → E3 → ℝ} {R ρ : ℝ}

/-- The fixed-radius windows of §3, expressed in units of reciprocal
curvature. The center, scale and rescaled integrand are shared by all
the conclusions. The initial hypothesis uses an open ball. -/
theorem white_dilations_of_nondecay (hs : embedded_surface S)
    (hp : proper_in S (ball (0 : E3) ρ \ {0})) (hρ : 0 < ρ) (hR : 0 < R)
    (hstat : stationary G S (ball (0 : E3) ρ \ {0}))
    (hi : IntegrableOn (fun x => gapBaseCurvature S x ^ 2) (S ∩ ball (0 : E3) R) μ)
    (hbad : ¬Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (p : E3) (ℓ : ℝ),
        let a := fun y : E3 => p + ℓ • y
        let T := a ⁻¹' S
        let V := a ⁻¹' (ball (0 : E3) ρ \ {0})
        let W := T ∩ closedBall (0 : E3) c
        p ∈ S ∧ ‖p‖ < δ ∧ 0 < ℓ ∧ ℓ < δ ∧
        embedded_surface T ∧ proper_in T V ∧ stationary (fun y v => G (a y) v) T V ∧
        closedBall (0 : E3) c ⊆ V ∧ IsCompact W ∧
        (0 : E3) ∈ T ∧ gapBaseCurvature T 0 = 1 ∧
        (∀ y ∈ W, gapBaseCurvature T y ≤ 2) ∧
        IntegrableOn (fun y => gapBaseCurvature T y ^ 2) W μ ∧
        (∫ y in W, gapBaseCurvature T y ^ 2 ∂μ) < δ := by
  have hi' := hi.mono_set (inter_subset_inter_right S
    (closedBall_subset_ball (half_lt_self hR)))
  obtain ⟨c, hc, hc', hw⟩ :=
    white_windows_of_nondecay hs hp hρ (half_pos hR) hi' hbad
  refine ⟨c, hc, hc', ?_⟩
  intro δ hδ
  obtain ⟨q, s, hq, hq', hpos, hsmall, hcenter, hsub, hcomp, hk, hint, hlt⟩ := hw δ hδ
  let e : E3 ≃ₜ E3 := (Homeomorph.smulOfNeZero s hpos.ne').trans (Homeomorph.addLeft q)
  have he (y : E3) : e y = q + s • y := rfl
  have he0 : e 0 = q := by rw [he, smul_zero, add_zero]
  let T := e ⁻¹' S
  let U := ball (0 : E3) ρ \ {0}
  let W := T ∩ closedBall (0 : E3) c
  have hball : e ⁻¹' closedBall q (s * c) = closedBall (0 : E3) c := by
    ext y
    rw [mem_preimage, mem_closedBall, mem_closedBall, he, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hpos.le, dist_zero_right, mul_le_mul_iff_right₀ hpos]
  have hw' : e ⁻¹' (S ∩ closedBall q (s * c)) = W := by
    rw [preimage_inter, hball]
  have hcW : IsCompact W := hw' ▸ e.isCompact_preimage.mpr hcomp
  have hW : e '' W = S ∩ closedBall q (s * c) := by
    rw [← hw', e.surjective.image_preimage]
  have h0 : e 0 ∈ S := he0.symm ▸ hq
  have hstat' : stationary (fun y v => G (e y) v) T (e ⁻¹' U) := by
    apply stationary_chart_dilation (x₀ := q) hpos
    change stationary G (e '' (e ⁻¹' S)) (e '' (e ⁻¹' U))
    rw [e.surjective.image_preimage, e.surjective.image_preimage]
    exact hstat
  have hint' : IntegrableOn (fun z => gapBaseCurvature S z ^ 2) (e '' W) μ := hW.symm ▸ hint
  obtain ⟨hiW, heW⟩ := integral_curvature_sq_dilation (p := q) hpos hs
    (show W ⊆ T from inter_subset_left) hcW.measurableSet hint'
  refine ⟨q, s, hq, hq', hpos, hsmall, embedded_surface_dilation hpos hs, ?_,
    hstat', ?_, hcW, h0, ?_, ?_, hiW, ?_⟩
  · change proper_in T (e ⁻¹' U)
    refine ⟨preimage_mono hp.1, ?_⟩
    unfold T
    rw [← e.preimage_closure, ← preimage_inter]
    exact preimage_mono hp.2
  · change closedBall (0 : E3) c ⊆ e ⁻¹' U
    rw [← hball]
    exact preimage_mono hsub
  · rw [gapBaseCurvature_dilation (p := q) hpos hs h0]
    change s * gapBaseCurvature S (e 0) = 1
    rwa [he0]
  · intro y hy
    rw [gapBaseCurvature_dilation hpos hs hy.1]
    exact hk (e y) (show y ∈ e ⁻¹' (S ∩ closedBall q (s * c)) from hw'.symm ▸ hy)
  · refine heW.trans_lt ?_
    change (∫ z in e '' W, gapBaseCurvature S z ^ 2 ∂μ) < δ
    rwa [hW]

end RemovableSingularityLean.RemovalCriteria
