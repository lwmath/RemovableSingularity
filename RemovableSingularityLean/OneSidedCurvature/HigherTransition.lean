/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherMoll
public import Mathlib.MeasureTheory.Function.Jacobian
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum

/-!
# Weak derivatives on overlapping graph charts

On a small overlap, the lower bound for the Jacobian controls the L² error of
the pulled-back smooth approximations. The upper bound for the differential
controls the coefficients of the chain rule. All tests are supported in the
overlap and the transition map only needs to be C¹ there.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory Set Filter Metric LocalGeometry
open scoped ENNReal ContDiff Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "D" => fderiv ℝ

variable {Φ : Plane → Plane} {p : Plane} {r t R c M : ℝ}
local notation "W" => ball p r
local notation "μ" => volume.restrict W
local notation "ν" => volume.restrict (B t)

private theorem transition_map_le
    (hΦ : ∀ y ∈ W, ContDiffAt ℝ 1 Φ y) (hinj : InjOn Φ W) (hmap : MapsTo Φ W (B t))
    (hc : 0 < c) (hdet : ∀ y ∈ W, c ≤ |(D Φ y).det|) :
    (μ).map Φ ≤ (ENNReal.ofReal c)⁻¹ • ν := by
  let J := fun y => ENNReal.ofReal |(D Φ y).det|
  have hd : ∀ y ∈ W, HasFDerivWithinAt Φ (D Φ y) W y := fun y hy =>
    ((hΦ y hy).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have he : ((μ).withDensity J).map Φ = volume.restrict (Φ '' W) :=
    map_withDensity_abs_det_fderiv_eq_addHaar volume measurableSet_ball.nullMeasurableSet hd hinj
  have hm : AEMeasurable Φ μ := ContinuousOn.aemeasurable
    (fun y hy => (hΦ y hy).continuousAt.continuousWithinAt) measurableSet_ball
  have hm' := hm.mono_ac (withDensity_absolutelyContinuous (μ) J)
  have hμ : ENNReal.ofReal c • μ ≤ (μ).withDensity J := by
    rw [← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact ENNReal.ofReal_le_ofReal (hdet y hy)
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply_of_aemeasurable hm hs, smul_apply, smul_eq_mul]
  have hh : ENNReal.ofReal c * μ (Φ ⁻¹' s) ≤ ν s := calc
    _ = (ENNReal.ofReal c • μ) (Φ ⁻¹' s) := rfl
    _ ≤ (μ).withDensity J (Φ ⁻¹' s) := hμ _
    _ = (((μ).withDensity J).map Φ) s := (Measure.map_apply_of_aemeasurable hm' hs).symm
    _ ≤ _ := by rw [he]; exact Measure.restrict_mono_set _ hmap.image_subset _
  calc
    _ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * μ (Φ ⁻¹' s)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
        ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_right hh _

private theorem transition_pairing {C : ℝ≥0∞} {w : ℕ → Plane → ℝ} {a b : Plane → ℝ}
    (hm : AEMeasurable Φ μ) (hc : C ≠ ⊤) (hle : (μ).map Φ ≤ C • ν)
    (hw : ∀ n, MemLp (w n) 2 ν) (ha : MemLp a 2 ν) (hb : MemLp b 2 μ)
    (ht : Tendsto (fun n => eLpNorm (w n - a) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y in W, b y * w n (Φ y)) atTop (𝓝 (∫ y in W, b y * a (Φ y))) := by
  have hw' (n) := ((hw n).of_measure_le_smul hc hle).comp_of_map hm
  have ha' := (ha.of_measure_le_smul hc hle).comp_of_map hm
  have ht' : Tendsto (fun n => eLpNorm (w n ∘ Φ - a ∘ Φ) 2 μ) atTop (𝓝 0) := by
    have hl := ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.rpow_ne_top_of_nonneg
      (ENNReal.toReal_nonneg (a := 1 / (2 : ℝ≥0∞))) hc))
    rw [mul_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) ?_
    intro n
    have h := ((hw n).sub ha).of_measure_le_smul hc hle
    change eLpNorm ((w n - a) ∘ Φ) 2 μ ≤ _
    rw [← eLpNorm_map_measure h.aestronglyMeasurable hm]
    exact eLpNorm_le_of_measure_le_smul hle
  have he {v : Plane → ℝ} (hv : MemLp v 2 μ) :
      ⟪hb.toLp b, hv.toLp v⟫ = ∫ y in W, b y * v y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hb.coeFn_toLp, hv.coeFn_toLp] with y hb' hv'
    rw [Real.inner_apply, hb', hv']
  have hu := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hw' _ ha').mpr ht'
  simpa only [he, Function.comp_apply] using
    (tendsto_const_nhds (x := hb.toLp b)).inner (𝕜 := ℝ) hu

private theorem transition_coeff
    (hΦ : ∀ y ∈ W, ContDiffAt ℝ 1 Φ y) (hD : ∀ y ∈ W, ‖D Φ y‖ ≤ M) (i k : Fin 2) :
    MemLp (fun y => (D Φ y (e i)) k) ⊤ μ := by
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hc : ContinuousOn (fun y => D Φ y (e i)) W := fun y hy =>
    (((hΦ y hy).fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have ha := (EuclideanSpace.proj k : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hc
  refine MemLp.of_bound (ha.aestronglyMeasurable measurableSet_ball) M ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  refine (PiLp.norm_apply_le _ _).trans ?_
  simpa only [(e).orthonormal.norm_eq_one, mul_one] using
    (D Φ y).le_of_opNorm_le (hD y hy) (e i)

private theorem transition_ibp {u ψ : Plane → ℝ}
    (hu : ∀ y ∈ W, ContDiffAt ℝ 1 u y) (v : Plane)
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (ht : tsupport ψ ⊆ W) :
    (∫ y in W, ψ y * D u y v) = -(∫ y in W, D ψ y v * u y) := by
  have h : ContinuousOn u (tsupport ψ) :=
    fun y hy => (hu y (ht hy)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun y => D u y v) (tsupport ψ) := fun y hy =>
    (((hu y (ht hy)).fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hdψ : Continuous (fun y => D ψ y v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi {g : Plane → ℝ} (hg : ContinuousOn g (tsupport ψ))
      (hz : ∀ y ∉ tsupport ψ, g y = 0) : Integrable g :=
    (hg.integrableOn_compact hs).integrable_of_forall_notMem_eq_zero hz
  have he (y) (hy : y ∉ tsupport ψ) : ψ y * D u y v = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have he' (y) (hy : y ∉ tsupport ψ) : D ψ y v * u y = 0 := by
    simp [fderiv_of_notMem_tsupport ℝ hy]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => he y (mt (@ht y) hy)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => he' y (mt (@ht y) hy))]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi (hdψ.continuousOn.mul h) he') (hi (hψ.continuous.continuousOn.mul hd) he)
    (hi (hψ.continuous.continuousOn.mul h) fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])
    (fun y _ => hψ.differentiable one_ne_zero y)
    (fun y hy => (hu y (ht hy)).differentiableAt one_ne_zero)

variable {f ψ : Plane → ℝ} {F : Fin 2 → Plane → ℝ}

private theorem transition_uniform {u : ℕ → Plane → ℝ}
    (hu : ∀ n, Continuous (u n)) (hf : ContinuousOn f (K t))
    (ht : TendstoUniformlyOn u f atTop (K t)) (hΦ : ContinuousOn Φ W)
    (hmap : MapsTo Φ W (B t)) (hψ : Continuous ψ) :
    Tendsto (fun n => ∫ y in W, ψ y * u n (Φ y)) atTop (𝓝 (∫ y in W, ψ y * f (Φ y))) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf
  have hi : IntegrableOn ψ W :=
    (hψ.continuousOn.integrableOn_compact (isCompact_closedBall p r)).mono_set
      ball_subset_closedBall
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖ψ y‖ * (1 + C))
    (Eventually.of_forall fun n => (hψ.continuousOn.mul
      ((hu n).comp_continuousOn hΦ)).aestronglyMeasurable measurableSet_ball)
    ?_ (hi.norm.mul_const _) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with n hn
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have h := ball_subset_closedBall (hmap hy)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add (u n (Φ y)) (f (Φ y))).trans
      (add_le_add (by rw [← dist_eq_norm, dist_comm]; exact (hn _ h).le) (hC _ h)))
      (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact (ht.tendsto_at (ball_subset_closedBall (hmap hy))).const_mul _

private theorem transition_smooth {u : Plane → ℝ} (hu : ContDiff ℝ 1 u)
    (hΦ : ∀ y ∈ W, ContDiffAt ℝ 1 Φ y) (i : Fin 2)
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (ht : tsupport ψ ⊆ W)
    (hi : ∀ k : Fin 2, IntegrableOn (fun y => (ψ y * (D Φ y (e i)) k) *
      D u (Φ y) (e k)) W) :
    (∑ k, ∫ y in W, (ψ y * (D Φ y (e i)) k) * D u (Φ y) (e k)) =
      -(∫ y in W, D ψ y (e i) * u (Φ y)) := by
  have h : ∀ y ∈ W, ContDiffAt ℝ 1 (u ∘ Φ) y :=
    fun y hy => hu.contDiffAt.comp y (hΦ y hy)
  refine Eq.trans ?_ (transition_ibp h (e i) hψ hs ht)
  rw [← integral_finsetSum _ (fun k _ => hi k)]
  refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
  rw [fderiv_comp _ (hu.differentiable one_ne_zero _) ((hΦ y hy).differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply]
  conv_rhs => rw [← (e).sum_repr (D Φ y (e i)), map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr, mul_assoc]

/-- The pullback of a weak partial on a planar chart overlap obeys
the ordinary chain rule. Neither chart needs an extension across the
boundary of its domain. -/
theorem higher_weak_transition (ht : 0 < t) (htR : t < R)
    (hf : ContinuousOn f (B R)) (hF : ∀ i, MemLp (F i) 4 (volume.restrict (B R)))
    (hw : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, F i x * ψ x) = -(∫ x in B R, f x * D ψ x (e i)))
    (hΦ : ∀ y ∈ W, ContDiffAt ℝ 1 Φ y) (hinj : InjOn Φ W) (hmap : MapsTo Φ W (B t))
    (hc : 0 < c) (hdet : ∀ y ∈ W, c ≤ |(D Φ y).det|) (hD : ∀ y ∈ W, ‖D Φ y‖ ≤ M)
    (i : Fin 2) :
    let A := fun y => ∑ k, (D Φ y (e i)) k * F k (Φ y)
    MemLp A 2 μ ∧ ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      (∫ y in W, A y * ψ y) = -(∫ y in W, f (Φ y) * D ψ y (e i)) := by
  intro A
  have hcΦ : ContinuousOn Φ W := fun y hy => (hΦ y hy).continuousAt.continuousWithinAt
  have hm : AEMeasurable Φ μ := hcΦ.aemeasurable measurableSet_ball
  have hle := transition_map_le hΦ hinj hmap hc hdet
  have hct := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'
  have hpull {v : Plane → ℝ} (hv : MemLp v 2 ν) : MemLp (v ∘ Φ) 2 μ :=
    (hv.of_measure_le_smul hct hle).comp_of_map hm
  have hF' (k) : MemLp (F k) 2 ν := by
    have : IsFiniteMeasure ν :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have h := (hF k).mono_measure (Measure.restrict_mono_set _ (ball_subset_ball htR.le))
    exact h.mono_exponent (by norm_num)
  have hA (k) := transition_coeff hΦ hD i k
  refine ⟨memLp_finsetSum _ (fun k _ => (hA k).mul (hpull (hF' k))), ?_⟩
  intro ψ hψ hs htψ
  obtain ⟨u, hu, huval, hud⟩ := exists_weak_smooth_approximation ht htR hf hF hw
  let V := fun k y => ψ y * (D Φ y (e i)) k
  let G := fun k n x => D (u n) x (e k)
  have hV (k) : MemLp (V k) 2 μ := by
    have hψ' : MemLp ψ 2 μ := (memLp_two_iff_integrable_sq
      hψ.continuous.aestronglyMeasurable).mpr
      (((hψ.continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall p r)).mono_set ball_subset_closedBall)
    exact hψ'.mul (hA k)
  have hG (k n) : MemLp (G k n) 2 ν :=
    jo_disk_memLp (((hu n).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn 2
  have hl : Tendsto (fun n => ∑ k, ∫ y in W, V k y * G k n (Φ y)) atTop
      (𝓝 (∑ k, ∫ y in W, V k y * F k (Φ y))) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    exact transition_pairing hm hct hle (hG k) (hF' k) (hV k) (hud k).2
  have hr := transition_uniform (fun n => (hu n).continuous)
    (hf.mono (closedBall_subset_ball htR)) huval hcΦ hmap
    (show Continuous (fun y => D ψ y (e i)) from
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have he := tendsto_nhds_unique_of_eventuallyEq hl hr.neg
    (Eventually.of_forall fun n => transition_smooth ((hu n).of_le (by simp)) hΦ i hψ hs htψ
      (fun k => (hV k).integrable_mul (hpull (hG k n))))
  have hi (k) : IntegrableOn (fun y => V k y * F k (Φ y)) W :=
    (hV k).integrable_mul (hpull (hF' k))
  rw [← integral_finsetSum _ (fun k _ => hi k)] at he
  simpa only [V, A, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using he

end RemovableSingularityLean.OneSidedCurvature
