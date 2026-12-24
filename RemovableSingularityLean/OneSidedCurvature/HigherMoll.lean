/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherMollL2
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interior approximation of weak derivatives in a graph chart

§4. Restrict a continuous coefficient to an intermediate
disk and convolve it with normalized smooth bumps. The translated bumps
are admissible tests on the original disk. Thus the classical partials
on the smaller disk are mollifications of the weak partials there.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory Set Filter Metric
open scoped ENNReal Convolution ContDiff Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "D" => fderiv ℝ
local notation "L" => ContinuousLinearMap.lsmul ℝ ℝ

variable {f g : Plane → ℝ} {x : Plane} {s r R : ℝ}

theorem higher_moll_test (b : ContDiffBump (0 : Plane))
    (hx : b.rOut + dist x 0 < s) :
    let ψ := fun y => b.normed volume (x - y)
    ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ B s ∧
    ∀ y v, D ψ y v = -D (b.normed volume) (x - y) v := by
  intro ψ
  have hc : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  have hs : tsupport ψ ⊆ closedBall x b.rOut := by
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    have h : x - y ∈ Function.support (b.normed volume) := hy
    rw [b.support_normed_eq, mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm x] at h
    exact ball_subset_closedBall h
  refine ⟨hc.comp (contDiff_const.sub contDiff_id),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport ψ) hs,
    hs.trans (closedBall_subset_ball' hx), ?_⟩
  intro y v
  have h := (hc.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y))
  rw [show D ψ y = _ from h.fderiv, ContinuousLinearMap.comp_apply, zero_sub,
    neg_apply, ContinuousLinearMap.id_apply, map_neg]

private theorem higher_moll_derivative (b : ContDiffBump (0 : Plane))
    (hx : b.rOut + dist x 0 < s) (hs : s < R) (hf : IntegrableOn f (B s)) (v : Plane)
    (hw : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ y in B R, g y * ψ y) = -(∫ y in B R, f y * D ψ y v)) :
    D (b.normed volume ⋆ (B s).indicator f) x v =
      (b.normed volume ⋆ (B R).indicator g) x := by
  let k := b.normed volume
  let ψ := fun y => k (x - y)
  let F := (B s).indicator f
  have hF : Integrable F := (integrable_indicator_iff measurableSet_ball).mpr hf
  have hk : ContDiff ℝ 1 k := b.contDiff_normed
  have hK : HasCompactSupport k := b.hasCompactSupport_normed
  obtain ⟨hc, hcp, ht, hd⟩ := higher_moll_test b hx
  have ht' : tsupport ψ ⊆ B R := ht.trans (ball_subset_ball hs.le)
  have he := hw ψ hc hcp ht'
  have hi := (hK.fderiv ℝ).convolutionExists_left ((L).precompL Plane)
    (hk.continuous_fderiv one_ne_zero) hF.locallyIntegrable x
  rw [(hK.hasFDerivAt_convolution_left (L) hk hF.locallyIntegrable x).fderiv,
    convolution_eq_swap, ContinuousLinearMap.integral_apply hi.integrable_swap,
    convolution_lsmul_swap]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (mt (@ht' y) hy), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [fderiv_of_notMem_tsupport ℝ (mt (@ht' y) hy), zero_apply, mul_zero])] at he
  calc
    _ = -(∫ y, f y * D ψ y v) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change D k (x - y) v * F y = -(f y * D ψ y v)
      have hd' : D ψ y v = -D k (x - y) v := hd y v
      by_cases hy : y ∈ B s
      · rw [hd', mul_neg, neg_neg, mul_comm, show F y = f y from indicator_of_mem hy f]
      · rw [show F y = 0 from indicator_of_notMem hy f, mul_zero,
          fderiv_of_notMem_tsupport ℝ (show y ∉ tsupport ψ from mt (@ht y) hy), zero_apply,
          mul_zero, neg_zero]
    _ = _ := by
      rw [← he]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change g y * ψ y = ψ y * (B R).indicator g y
      by_cases hy : y ∈ B R
      · rw [indicator_of_mem hy g, mul_comm]
      · rw [image_eq_zero_of_notMem_tsupport (mt (@ht' y) hy), mul_zero, zero_mul]

private theorem higher_moll_eLpNorm {w : ℕ → Plane → ℝ}
    (hw : ∀ n, MemLp (w n) 2 (volume.restrict (B r)))
    (ht : Tendsto (fun n => ∫ x in B r, (w n x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (w n) 2 (volume.restrict (B r))) atTop (𝓝 0) := by
  have hh := ENNReal.tendsto_ofReal
    (ht.rpow_const_nhds_zero (show 0 < (2 : ℝ)⁻¹ by positivity))
  rw [ENNReal.ofReal_zero] at hh
  refine hh.congr fun n => ?_
  rw [(hw n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp

/-- Smooth approximation on the strictly smaller disk with a common
sequence for both partials. The height converges uniformly up to the
smaller boundary, and the partials converge strongly in L². -/
theorem exists_weak_smooth_approximation {g : Fin 2 → Plane → ℝ}
    (hr : 0 < r) (hrR : r < R) (hf : ContinuousOn f (B R))
    (hg : ∀ i, MemLp (g i) 4 (volume.restrict (B R)))
    (hw : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, g i x * ψ x) = -(∫ x in B R, f x * D ψ x (e i))) :
    ∃ u : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (u n)) ∧
      TendstoUniformlyOn u f atTop (K r) ∧
      ∀ i, Tendsto (fun n => ∫ x in B r, (D (u n) x (e i) - g i x) ^ 2) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => D (u n) x (e i) - g i x) 2
          (volume.restrict (B r))) atTop (𝓝 0) := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  let F := (B s).indicator f
  have hfc := hf.mono (closedBall_subset_ball hsR)
  have hfi : IntegrableOn f (B s) :=
    (hfc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hF : Integrable F := hfi.integrable_indicator measurableSet_ball
  let δ := min r ((s - r) / 2)
  have hδ : 0 < δ := lt_min hr (half_pos (sub_pos.mpr hrs))
  let t := fun n : ℕ => min δ (1 / ((n : ℝ) + 1))
  have ht (n : ℕ) : 0 < t n := lt_min hδ (by positivity)
  let b := fun n : ℕ => (⟨t n / 2, t n, half_pos (ht n), half_lt_self (ht n)⟩ :
    ContDiffBump (0 : Plane))
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    simpa only [min_eq_right hδ.le] using (tendsto_const_nhds (x := δ)).min
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hbr (n) : (b n).rOut ≤ 2 * (b n).rIn := by
    change t n ≤ 2 * (t n / 2)
    linarith
  have hbs (n) (x) (hx : x ∈ K r) : (b n).rOut + dist x 0 < s := by
    have h : (b n).rOut ≤ (s - r) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [h, mem_closedBall.mp hx, hrs]
  let u := fun n => (b n).normed volume ⋆ F
  have hu (n) : ContDiff ℝ ∞ (u n) :=
    (b n).hasCompactSupport_normed.contDiff_convolution_left (L)
      (b n).contDiff_normed hF.locallyIntegrable
  refine ⟨u, hu, ?_, ?_⟩
  · have hc := (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hfc
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨a, ha, hdist⟩ := Metric.uniformContinuousOn_iff.mp hc _ (half_pos hε)
    filter_upwards [hb.eventually (gt_mem_nhds ha)] with n hn x hx
    have hx' := closedBall_subset_ball hrs hx
    have he : F x = f x := indicator_of_mem hx' _
    rw [← he, dist_comm]
    refine ((b n).dist_normed_convolution_le hF.aestronglyMeasurable ?_).trans_lt (half_lt_self hε)
    intro y hy
    have hy' := closedBall_subset_ball' (hbs n x hx) (ball_subset_closedBall hy)
    rw [he, show F y = f y from indicator_of_mem hy' _]
    exact (hdist y (ball_subset_closedBall hy') x (ball_subset_closedBall hx')
      ((mem_ball.mp hy).trans hn)).le
  intro i
  have : IsFiniteMeasure (volume.restrict (B R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let G := (B R).indicator (g i)
  have hg₂ : MemLp (g i) 2 (volume.restrict (B R)) := (hg i).mono_exponent (by norm_num)
  have hG₂ : MemLp G 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hg₂
  have hG : Integrable G :=
    (integrable_indicator_iff measurableSet_ball).mpr (hg₂.integrable (by norm_num))
  obtain ⟨hi, hlim⟩ := higher_moll_l2 hb hbr hG hG₂.integrable_sq
  have hsq : Tendsto (fun n => ∫ x in B r, (D (u n) x (e i) - g i x) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) ?_ hlim
    intro n
    refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := B r) (hi n)
      (Eventually.of_forall fun x => sq_nonneg _))
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have he : D (u n) x (e i) = ((b n).normed volume ⋆ G) x :=
      higher_moll_derivative (b n) (hbs n x (ball_subset_closedBall hx)) hsR hfi (e i) (hw i)
    rw [he, ← show G x = g i x from indicator_of_mem (ball_subset_ball hrR.le hx) _]
  refine ⟨hsq, higher_moll_eLpNorm ?_ hsq⟩
  intro n
  have hc : Continuous (fun x => D (u n) x (e i)) :=
    ((hu n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hm : MemLp (fun x => D (u n) x (e i)) 2 (volume.restrict (B r)) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      (((hc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        ball_subset_closedBall)
  exact hm.sub (hg₂.mono_measure (Measure.restrict_mono_set _ (ball_subset_ball hrR.le)))

end RemovableSingularityLean.OneSidedCurvature
