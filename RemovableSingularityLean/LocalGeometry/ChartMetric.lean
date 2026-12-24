/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartIntegrand
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
import RemovableSingularityLean.LocalGeometry.ChartMetricPath
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Near-isometry for the chart metric

For §2, compactness of the Euclidean unit sphere
makes the comparison of norms of the inverse chart differential uniform
in the direction. Postcompose the chart with the differential of its
inverse at the center. Apply the local path estimate to this map and
its inverse.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped Bundle ContDiff ENNReal Manifold Topology
open Bundle Set Filter Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    [g : IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
    {e : OpenPartialHomeomorph N E3} {y : E3}

private theorem continuousAt_norm_chartLift
    (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target) (hy : y ∈ e.target) (v : E3) :
    ContinuousAt (fun p : E3 × E3 => ‖chartLift e p.1 p.2‖) (y, v) := by
  have hw := contMDiffAt_chartLift hs (p := (y, v)) contDiffAt_fst contDiffAt_snd hy
  simp only [norm_eq_sqrt_real_inner]
  exact (hw.inner_bundle hw).continuousAt.sqrt

private theorem eventually_chartLift_unit_comparison
    (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target) (hy : y ∈ e.target)
    (hinj : Function.Injective (chartLift e y)) {K : ℝ} (hK : 1 < K) :
    ∀ᶠ z in 𝓝 y, ∀ v ∈ Metric.sphere (0 : E3) 1,
      ‖chartLift e z v‖ < K * ‖chartLift e y v‖ ∧
      ‖chartLift e y v‖ < K * ‖chartLift e z v‖ := by
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro v hv
  have hv' : v ≠ 0 := by
    intro h
    simp [h] at hv
  have hp : 0 < ‖chartLift e y v‖ :=
    norm_pos_iff.mpr (fun hm => hv' (hinj (hm.trans (map_zero _).symm)))
  have hlt : ‖chartLift e y v‖ < K * ‖chartLift e y v‖ := lt_mul_of_one_lt_left hp hK
  have ha := continuousAt_norm_chartLift hs hy v
  have hb : ContinuousAt (fun p : E3 × E3 => ‖chartLift e y p.2‖) (y, v) :=
    ((chartLift e y).continuous.comp continuous_snd).norm.continuousAt
  exact (ha.eventually_lt (continuousAt_const.mul hb) hlt).and
    (hb.eventually_lt (continuousAt_const.mul ha) hlt)

private theorem eNorm_le_of_unit {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : ℝ} (hK : 0 ≤ K)
    (A : E3 →L[ℝ] F) (B : E3 →L[ℝ] G)
    (h : ∀ v ∈ Metric.sphere (0 : E3) 1, ‖A v‖ < K * ‖B v‖) (v : E3) :
    ‖A v‖ₑ ≤ ENNReal.ofReal K * ‖B v‖ₑ := by
  by_cases hv : v = 0
  · simp [hv]
  have hu : NormedSpace.normalize v ∈ Metric.sphere (0 : E3) 1 :=
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hv)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  rw [← NormedSpace.norm_smul_normalize v, map_smul, map_smul, norm_smul, norm_smul,
    mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (h _ hu).le (norm_nonneg _)

/-- The infinitesimal comparison, uniform over the tangent vectors on one neighborhood. -/
theorem eventually_chartLift_comparison
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hy : y ∈ e.target) {K : ℝ} (hK : 1 < K) :
    ∀ᶠ z in 𝓝 y, ∀ v : E3,
      ‖chartLift e z v‖ₑ ≤ ENNReal.ofReal K * ‖chartLift e y v‖ₑ ∧
      ‖chartLift e y v‖ₑ ≤ ENNReal.ofReal K * ‖chartLift e z v‖ₑ := by
  have hK' := zero_le_one.trans hK.le
  filter_upwards [eventually_chartLift_unit_comparison hs hy
    (chartLift_bijective he hs hy).1 hK] with z hz
  exact fun v => ⟨eNorm_le_of_unit hK' _ _ (fun u hu => (hz u hu).1) v,
    eNorm_le_of_unit hK' _ _ (fun u hu => (hz u hu).2) v⟩

variable [IsRiemannianManifold I₃ N]

section Distances

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {K : ℝ≥0∞} (hK₀ : K ≠ 0) (hK : K ≠ ⊤)

include hK₀ hK
omit g [IsManifold I₃ ∞ N]

private theorem chart_edist_upper
    (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target) (hy : y ∈ e.target)
    (L : E3 ≃L[ℝ] F)
    (h : ∀ᶠ z in 𝓝 y, ∀ v, ‖chartLift e z v‖ₑ ≤ K * ‖L v‖ₑ) :
    ∃ U ∈ 𝓝 y, ∀ z ∈ U, ∀ w ∈ U, edist (e.symm z) (e.symm w) ≤ K * edist (L z) (L w) := by
  let f := e.symm ∘ L.symm
  have hf : ∀ᶠ u in 𝓝 (L y), ContMDiffAt 𝓘(ℝ, F) I₃ 1 f u ∧
      ∀ v, ‖mfderiv 𝓘(ℝ, F) I₃ f u v‖ₑ ≤ K * ‖v‖ₑ := by
    have hL := L.symm.continuous.tendsto (L y)
    rw [L.symm_apply_apply] at hL
    filter_upwards [hL.eventually h, hL (e.open_target.mem_nhds hy)] with u hu hut
    have h₁ : ContMDiffAt I₃ I₃ 1 e.symm (L.symm u) :=
      (hs.contMDiffAt (e.open_target.mem_nhds hut)).of_le (by simp)
    have h₂ : ContMDiffAt 𝓘(ℝ, F) I₃ 1 L.symm u := L.symm.toContinuousLinearMap.contMDiffAt
    refine ⟨h₁.comp u h₂, fun v => ?_⟩
    rw [eNorm_tangentSpace_vectorSpace (v := v)]
    unfold f
    rw [mfderiv_comp u (h₁.mdifferentiableAt one_ne_zero) (h₂.mdifferentiableAt one_ne_zero),
      mfderiv_eq_fderiv, L.symm.fderiv]
    have hv := hu (L.symm (NormedSpace.fromTangentSpace u v))
    rw [L.apply_symm_apply] at hv
    exact hv
  obtain ⟨U, hU, hpair⟩ := exists_local_edist_le_of_mfderiv hK₀ hK hf
  refine ⟨L ⁻¹' U, L.continuous.continuousAt.preimage_mem_nhds hU, fun z hz w hw => ?_⟩
  simpa only [f, Function.comp_apply, L.symm_apply_apply] using hpair (L z) hz (L w) hw

private theorem chart_edist_lower
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hy : y ∈ e.target) (L : E3 →L[ℝ] F)
    (h : ∀ᶠ z in 𝓝 y, ∀ v, ‖L v‖ₑ ≤ K * ‖chartLift e z v‖ₑ) :
    ∃ U ∈ 𝓝 y, ∀ z ∈ U, ∀ w ∈ U, edist (L z) (L w) ≤ K * edist (e.symm z) (e.symm w) := by
  let f := L ∘ e
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨he.mdifferentiableOn (by simp), hs.mdifferentiableOn (by simp)⟩
  have hf : ∀ᶠ x in 𝓝 (e.symm y), ContMDiffAt I₃ 𝓘(ℝ, F) 1 f x ∧
      ∀ v, ‖mfderiv I₃ 𝓘(ℝ, F) f x v‖ₑ ≤ K * ‖v‖ₑ := by
    rw [e.symm.eventually_nhds _ hy]
    filter_upwards [h, e.open_target.mem_nhds hy] with z hz hzt
    have h₁ : ContMDiffAt I₃ I₃ 1 e (e.symm z) :=
      (he.contMDiffAt (e.open_source.mem_nhds (e.map_target hzt))).of_le (by simp)
    have h₂ : ContMDiffAt I₃ 𝓘(ℝ, F) 1 L (e (e.symm z)) := L.contMDiffAt
    refine ⟨h₂.comp _ h₁, fun v => ?_⟩
    obtain ⟨u, rfl⟩ := (chartLift_bijective he hs hzt).2 v
    unfold f
    rw [mfderiv_comp _ (h₂.mdifferentiableAt one_ne_zero) (h₁.mdifferentiableAt one_ne_zero),
      mfderiv_eq_fderiv, L.fderiv, eNorm_tangentSpace_vectorSpace]
    have heq : NormedSpace.fromTangentSpace _ (mfderiv I₃ I₃ e (e.symm z) (chartLift e z u)) = u :=
      DFunLike.congr_fun (hd.comp_symm_deriv hzt) u
    change ‖L (NormedSpace.fromTangentSpace _ (mfderiv I₃ I₃ e (e.symm z) (chartLift e z u)))‖ₑ ≤ _
    rw [heq]
    exact hz u
  obtain ⟨U, hU, hpair⟩ := exists_local_edist_le_of_mfderiv hK₀ hK hf
  refine ⟨e.target ∩ e.symm ⁻¹' U,
    inter_mem (e.open_target.mem_nhds hy) ((e.continuousAt_symm hy).preimage_mem_nhds hU),
    fun z hz w hw => ?_⟩
  simpa only [f, Function.comp_apply, e.right_inv hz.1, e.right_inv hw.1] using
    hpair (e.symm z) hz.2 (e.symm w) hw.2

end Distances

/-- For any factor greater than one, the distances of all pairs of points in
one open patch compare with those of the differential at its center. The
ambient distance is the Riemannian distance on the whole manifold. -/
theorem chart_metric_comparison
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hy : y ∈ e.target) {K : ℝ} (hK : 1 < K) :
    ∃ U : Set E3, IsOpen U ∧ y ∈ U ∧ U ⊆ e.target ∧ ∀ z ∈ U, ∀ w ∈ U,
      edist (e.symm z) (e.symm w) ≤
        ENNReal.ofReal K * edist (chartLift e y z) (chartLift e y w) ∧
      edist (chartLift e y z) (chartLift e y w) ≤
        ENNReal.ofReal K * edist (e.symm z) (e.symm w) := by
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨he.mdifferentiableOn (by simp), hs.mdifferentiableOn (by simp)⟩
  let L : E3 ≃L[ℝ] TangentSpace I₃ (e.symm y) :=
    (NormedSpace.fromTangentSpace y).symm.trans (hd.symm.mfderiv hy)
  have hk : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hK)).ne'
  have h := eventually_chartLift_comparison he hs hy hK
  obtain ⟨V, hV, hupper⟩ := chart_edist_upper hk ENNReal.ofReal_ne_top hs hy L
    (h.mono fun _ hz v => (hz v).1)
  obtain ⟨W, hW, hlower⟩ := chart_edist_lower hk ENNReal.ofReal_ne_top he hs hy (chartLift e y)
    (h.mono fun _ hz v => (hz v).2)
  obtain ⟨U, hU, hopen, hyU⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds hy) (inter_mem hV hW))
  exact ⟨U, hopen, hyU, hU.trans inter_subset_left, fun z hz w hw =>
    ⟨hupper z (hU hz).2.1 w (hU hw).2.1, hlower z (hU hz).2.2 w (hU hw).2.2⟩⟩

end RemovableSingularityLean.LocalGeometry

end
