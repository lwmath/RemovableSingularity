/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Energy under a Euclidean change of scale

§2. Translation and dilation preserve the unit normals of a
regular level surface. The normalized two-dimensional Hausdorff measure scales
by the square of the dilation, which accounts for the entire energy factor.
The argument uses only the local C¹ witnesses in the energy definition.
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace RemovableSingularityLean.LocalGeometry

variable {x₀ y : E3} {t a b : ℝ} {S W : Set E3} {G : E3 → E3 → ℝ}

private theorem measurableEmbedding_dilation (x₀ : E3) (ht : 0 < t) :
    MeasurableEmbedding (fun y : E3 => x₀ + t • y) :=
  ((Homeomorph.smulOfNeZero t ht.ne').trans (Homeomorph.addLeft x₀)).measurableEmbedding

/-- Dilation of any set scales its normalized area by `t²`. -/
theorem surfaceMeasure_chart_dilation (x₀ : E3) (ht : 0 < t) (S : Set E3) :
    surfaceMeasure E3 ((fun y : E3 => x₀ + t • y) '' S) =
      ENNReal.ofReal (t ^ 2) * surfaceMeasure E3 S := by
  have he : (fun y : E3 => x₀ + t • y) '' S = (fun z => x₀ + z) '' (t • S) := by
    rw [← Set.image_smul, Set.image_image]
  rw [surfaceMeasure, smul_apply, smul_apply, he,
    (isometry_add_left x₀).hausdorffMeasure_image (.inl (by norm_num)),
    Measure.hausdorffMeasure_smul₀ (by norm_num) ht.ne', NNReal.rpow_two, ENNReal.smul_def,
    ENNReal.coe_nnreal_eq, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, abs_of_pos ht,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm]

private theorem restrict_surfaceMeasure_dilation (x₀ : E3) (ht : 0 < t) (S : Set E3) :
    let A := fun y : E3 => x₀ + t • y
    (surfaceMeasure E3).restrict (A '' S) = ENNReal.ofReal (t ^ 2) •
      Measure.map A ((surfaceMeasure E3).restrict S) := by
  intro A
  ext s hs
  have hA : Measurable A := (measurableEmbedding_dilation x₀ ht).measurable
  rw [Measure.restrict_apply hs, smul_apply, Measure.map_apply hA hs,
    Measure.restrict_apply (hA hs), ← Set.image_preimage_inter]
  exact surfaceMeasure_chart_dilation x₀ ht _

/-- The density of the pullback integrand uses the same normal vector. -/
theorem surface_density_chart_dilation (ht : 0 < t)
    (h : surface_density G ((fun z : E3 => x₀ + t • z) '' S) (x₀ + t • y) a) :
    surface_density (fun z v => G (x₀ + t • z) v) S y a := by
  let A := fun z : E3 => x₀ + t • z
  have hinj : Function.Injective A := (measurableEmbedding_dilation x₀ ht).injective
  obtain ⟨hy, f, n, hf, hn, ho, ha⟩ := h
  have hA : ContDiffAt ℝ 1 A y :=
    contDiffAt_const.add (contDiffAt_id.const_smul t)
  have hA' : HasFDerivAt A (t • ContinuousLinearMap.id ℝ E3) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul t).const_add x₀
  have hc : ContDiffAt ℝ 1 f (A y) := hf.1.contDiffAt
  have hder (v : E3) : fderiv ℝ (f ∘ A) y v = t * fderiv ℝ f (A y) v := by
    rw [((hc.differentiableAt one_ne_zero).hasFDerivAt.comp y hA').fderiv,
      ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  have hker (v : E3) (hv : fderiv ℝ (f ∘ A) y v = 0) : fderiv ℝ f (A y) v = 0 := by
    rw [hder] at hv
    exact (mul_eq_zero.mp hv).resolve_left ht.ne'
  have hg : defines_surface_at 1 (f ∘ A) S y := by
    refine ⟨(hc.comp y hA).contMDiffAt, ?_, ?_⟩
    · intro hz
      apply hf.2.1
      rw [mfderiv_eq_fderiv] at hz ⊢
      ext v
      exact hker v (DFunLike.congr_fun hz v)
    · filter_upwards [hA.continuousAt.eventually hf.2.2] with z hz
      exact (hinj.mem_set_image).symm.trans hz
  refine ⟨hinj.mem_set_image.mp hy, f ∘ A, n, hg, ?_, ?_, ha⟩
  · exact norm_tangentSpace_vectorSpace.trans (norm_tangentSpace_vectorSpace.symm.trans hn)
  · intro v hv
    apply ho v
    rw [mfderiv_eq_fderiv] at hv ⊢
    exact hker v hv

/-- Pull back energy by `y ↦ x₀ + t • y`, dividing by the area factor. -/
theorem has_energy_chart_dilation (ht : 0 < t)
    (h : has_energy G ((fun y : E3 => x₀ + t • y) '' S) ((fun y : E3 => x₀ + t • y) '' W) b) :
    has_energy (fun y v => G (x₀ + t • y) v) S W (b / t ^ 2) := by
  let A := fun y : E3 => x₀ + t • y
  have hA : MeasurableEmbedding A := measurableEmbedding_dilation x₀ ht
  obtain ⟨hm, d, hi, hd, hb⟩ := h
  have hμ : (surfaceMeasure E3).restrict (A '' S ∩ A '' W) =
      ENNReal.ofReal (t ^ 2) • Measure.map A ((surfaceMeasure E3).restrict (S ∩ W)) := by
    rw [← Set.image_inter hA.injective]
    exact restrict_surfaceMeasure_dilation x₀ ht _
  refine ⟨hA.measurableSet_image.mp ?_, d ∘ A, ?_, ?_, ?_⟩
  · rw [Set.image_inter hA.injective]
    exact hm
  · unfold IntegrableOn at hi
    rw [hμ] at hi
    exact hA.integrable_map_iff.mp
      ((integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ht 2))
        ENNReal.ofReal_ne_top).mp hi)
  · intro y hy
    exact surface_density_chart_dilation ht
      (hd (A y) ⟨mem_image_of_mem A hy.1, mem_image_of_mem A hy.2⟩)
  · rw [hμ, integral_smul_measure, hA.integral_map, ENNReal.toReal_ofReal (sq_nonneg t),
      smul_eq_mul] at hb
    rw [hb, mul_div_cancel_left₀ _ (pow_pos ht 2).ne']
    rfl

/-- The factor `t²` accounts for the complete energy change under dilation,
with no regularity or homogeneity assumption on `G`. -/
theorem has_energy_chart_dilation_iff (ht : 0 < t) :
    has_energy G ((fun y : E3 => x₀ + t • y) '' S) ((fun y : E3 => x₀ + t • y) '' W)
      (t ^ 2 * b) ↔ has_energy (fun y v => G (x₀ + t • y) v) S W b := by
  constructor
  · intro h
    simpa only [mul_div_cancel_left₀ _ (pow_pos ht 2).ne'] using has_energy_chart_dilation ht h
  intro h
  let A := fun y : E3 => x₀ + t • y
  let B := fun z : E3 => -(t⁻¹ • x₀) + t⁻¹ • z
  have hl : Function.LeftInverse B A := by
    intro y
    simp only [A, B, smul_add, inv_smul_smul₀ ht.ne', neg_add_cancel_left]
  have hr : Function.RightInverse B A := by
    intro z
    simp only [A, B, smul_add, smul_neg, smul_inv_smul₀ ht.ne', add_neg_cancel_left]
  have h' : has_energy (fun y v => G (A y) v) (B '' (A '' S)) (B '' (A '' W)) b := by
    rw [hl.image_image, hl.image_image]
    exact h
  have h'' := has_energy_chart_dilation (x₀ := -(t⁻¹ • x₀)) (inv_pos.mpr ht) h'
  change has_energy (fun z v => G (A (B z)) v) (A '' S) (A '' W) (b / (t⁻¹) ^ 2) at h''
  simpa only [hr _, inv_pow, div_inv_eq_mul, mul_comm b] using h''

end RemovableSingularityLean.LocalGeometry
