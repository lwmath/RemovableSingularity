/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.NormalCharts
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing capacity at a point of an embedded surface

§3. The local normal chart gives quadratic upper area growth.
Average nested smooth bumps whose transition regions are disjoint.
The Dirichlet integral of the average of N bumps is bounded by C/N,
the discrete logarithmic cutoff estimate. All derivatives are ambient.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory FiniteGenus
open scoped ENNReal NNReal RealInnerProductSpace Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {S : Set E} {μ : Measure E} {r : ℝ} {f : E → ℝ}

/-- Quadratic area growth from a local embedded chart. A restriction to
any energy window is allowed. -/
theorem embedded_area_growth (hs : embedded_surface S) (h₀ : (0 : E) ∈ S)
    (hμ : μ ≤ (surfaceMeasure E).restrict S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), μ.real (closedBall 0 r) ≤ C * r ^ 2 := by
  obtain ⟨_, φ, _, _, hφ, _, ⟨Q, _, he⟩, _⟩ := exists_normal_chart hs h₀
  obtain ⟨L, T, hT, hL⟩ := (hφ.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  obtain ⟨a, ha, ha'⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨b, hb, hb'⟩ := Metric.mem_nhds_iff.mp he
  let _ : (μH[2] : Measure Plane).IsAddHaarMeasure := by
    simpa using (isAddHaarMeasure_hausdorffMeasure («E» := Plane))
  let C := ENNReal.ofReal (Real.pi / 4) * ((L : ℝ≥0∞) ^ (2 : ℝ)) *
    (μH[2] : Measure Plane) (closedBall 0 ‖Q‖)
  have hc : C ≠ ∞ := by
    have hL' : (L : ℝ≥0∞) ^ (2 : ℝ) ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top).ne
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL')
      (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  have ht : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * ‖Q‖ < a :=
    ((continuousAt_id.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa only [zero_mul] using ha : (0 : ℝ) * ‖Q‖ < a))
  filter_upwards [ht, Ioo_mem_nhdsGT hb] with r hr hbr
  let D := closedBall (0 : Plane) (r * ‖Q‖)
  have hd : D ⊆ T := (closedBall_subset_ball hr).trans ha'
  have him : closedBall (0 : E) r ∩ S ⊆ φ '' D := by
    rintro x ⟨hx, hx'⟩
    have hy := hb' (closedBall_subset_ball hbr.2 hx) hx'
    rw [sub_zero] at hy
    refine ⟨Q x, ?_, hy⟩
    rw [mem_closedBall, dist_zero_right, mul_comm]
    exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall, dist_zero_right] using hx) (norm_nonneg _))
  have hbound : μ (closedBall 0 r) ≤ C * ENNReal.ofReal (r ^ 2) := by
    refine (hμ (closedBall 0 r)).trans ?_
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
    refine (measure_mono him).trans ?_
    rw [surfaceMeasure, smul_apply, smul_eq_mul]
    refine (mul_le_mul_right ((hL.mono hd).hausdorffMeasure_image_le
      (by norm_num : (0 : ℝ) ≤ 2)) _).trans ?_
    unfold D C
    rw [Measure.addHaar_closedBall_mul_of_pos _ _ hbr.1, finrank_euclideanSpace_fin]
    exact le_of_eq (by ring)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) hbound
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] using hreal

private theorem scaled_bump (r : ℝ) (hr : 0 < r)
    (b : ContDiffBump (0 : E)) (hb : b.rOut = 1)
    {M : ℝ} (hM : ∀ x, ‖fderiv ℝ b x‖ ≤ M) :
    ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ f =ᶠ[𝓝 0] 1 ∧
      (∀ x ∉ closedBall (0 : E) r, f =ᶠ[𝓝 x] 0) ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ M / r := by
  let L : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  have hc : ContDiff ℝ 1 b := b.contDiff
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using L.continuous.tendsto 0
  refine ⟨b ∘ L, hc.comp L.contDiff, fun _ => ⟨b.nonneg, b.le_one⟩,
    b.eventuallyEq_one.comp_tendsto ht, ?_, ?_⟩
  · intro x hx
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    refine b.zero_of_le_dist ?_
    have h : r < ‖y‖ := by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right,
      not_le] using hy
    rw [hb, dist_zero_right]
    change 1 ≤ ‖r⁻¹ • y‖
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, le_inv_mul_iff₀ hr, mul_one]
    exact h.le
  · intro x
    rw [fderiv_comp _ (hc.differentiable one_ne_zero _) L.differentiableAt, L.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hL : ‖L‖ = r⁻¹ := by
      rw [show L = r⁻¹ • ContinuousLinearMap.id ℝ E from rfl, norm_smul, norm_inv,
        Real.norm_of_nonneg hr.le, ContinuousLinearMap.norm_id, mul_one]
    rw [hL, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hM _) (inv_nonneg.mpr hr.le)

variable [IsFiniteMeasure μ]

private theorem uniform_bump_energy {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ.real (closedBall 0 r) ≤ C * r ^ 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ U ∈ 𝓝 (0 : E),
      ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ f =ᶠ[𝓝 0] 1 ∧
        (∀ x ∉ U, f =ᶠ[𝓝 x] 0) ∧ Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ ∧
        (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) ≤ A := by
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ 1 b := b.contDiff
  obtain ⟨M, hM⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv one_ne_zero)
  refine ⟨C * M ^ 2, by positivity, ?_⟩
  intro U hU
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨r, hg', hr, hrs⟩ := (hg.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hs))).exists
  obtain ⟨f, hf, hb', h₁, h₀, hd⟩ := scaled_bump r hr b rfl hM
  have hi : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ := by
    refine Integrable.mono' (integrable_const ((M / r) ^ 2))
      (((hf.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hd x) 2
  refine ⟨f, hf, hb', h₁, fun x hx => h₀ _ (fun h => hx (hs'
    (closedBall_subset_ball hrs h))), hi, ?_⟩
  have hz (x : E) (hx : x ∉ closedBall (0 : E) r) : ‖fderiv ℝ f x‖ ^ 2 = 0 := by
    rw [(h₀ x hx).fderiv_eq]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _ in closedBall (0 : E) r, (M / r) ^ 2 ∂μ :=
      integral_mono hi.integrableOn (integrable_const _)
        (fun x => pow_le_pow_left₀ (norm_nonneg _) (hd x) 2)
    _ = μ.real (closedBall 0 r) * (M / r) ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (C * r ^ 2) * (M / r) ^ 2 := mul_le_mul_of_nonneg_right hg' (sq_nonneg _)
    _ = C * M ^ 2 := by field_simp

private theorem nested_bump_sum {A : ℝ} {U : Set E} (hU : U ∈ 𝓝 (0 : E))
    (hA : ∀ V ∈ 𝓝 (0 : E),
      ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ f =ᶠ[𝓝 0] 1 ∧
        (∀ x ∉ V, f =ᶠ[𝓝 x] 0) ∧ Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ ∧
        (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) ≤ A) (N : ℕ) :
    ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ N) ∧
      f =ᶠ[𝓝 0] (fun _ => (N : ℝ)) ∧ (∀ x ∉ U, f =ᶠ[𝓝 x] 0) ∧
      Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ ∧
      (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) ≤ N * A := by
  induction N with
  | zero =>
    refine ⟨0, contDiff_const, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
    exact EventuallyEq.rfl
  | succ N ih =>
    obtain ⟨f, hf, hb, hN, hf₀, hi, hE⟩ := ih
    let V := U ∩ {x | f =ᶠ[𝓝 x] fun _ => (N : ℝ)}
    have hV : V ∈ 𝓝 (0 : E) := inter_mem hU hN.eventuallyEq_nhds
    obtain ⟨g, hg, hc, h₁, hg₀, hj, hG⟩ := hA V hV
    have he : (fun x => ‖fderiv ℝ (f + g) x‖ ^ 2) =
        (fun x => ‖fderiv ℝ f x‖ ^ 2 + ‖fderiv ℝ g x‖ ^ 2) := by
      funext x
      rw [fderiv_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
      by_cases hx : x ∈ V
      · rw [hx.2.fderiv_eq]
        simp
      · rw [(hg₀ _ hx).fderiv_eq]
        simp
    refine ⟨f + g, hf.add hg, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [Pi.add_apply, Nat.cast_succ]
      exact ⟨add_nonneg (hb x).1 (hc x).1, add_le_add (hb x).2 (hc x).2⟩
    · filter_upwards [hN, h₁] with x hx hx'
      simp only [Pi.add_apply, hx, hx', Pi.one_apply, Nat.cast_succ]
    · intro x hx
      filter_upwards [hf₀ _ hx, hg₀ _ (fun h => hx h.1)] with y hy hy'
      simp only [Pi.add_apply, hy, hy', Pi.zero_apply, add_zero]
    · rw [he]
      exact hi.add hj
    · rw [he, integral_add hi hj, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add hE hG

/-- The averaged smooth cutoff has the discrete logarithmic energy bound
A/N. Its transition belongs to the prescribed neighborhood of zero. -/
theorem embedded_log_cutoff (hs : embedded_surface S) (h₀ : (0 : E) ∈ S)
    (hμ : μ ≤ (surfaceMeasure E).restrict S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ U ∈ 𝓝 (0 : E), ∀ N : ℕ, 0 < N →
      ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ f =ᶠ[𝓝 0] 1 ∧
        (∀ x ∉ U, f =ᶠ[𝓝 x] 0) ∧ Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ ∧
        (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) ≤ A / N := by
  obtain ⟨C, hC, hc⟩ := embedded_area_growth hs h₀ hμ
  obtain ⟨A, hA, ha⟩ := uniform_bump_energy hC hc
  refine ⟨A, hA, ?_⟩
  intro U hU N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨f, hf, hb, h₁, hf₀, hi, he⟩ := nested_bump_sum hU ha N
  let c := (N : ℝ)⁻¹
  have hc' : 0 ≤ c := inv_nonneg.mpr hn.le
  have hmul : c * N = 1 := inv_mul_cancel₀ hn.ne'
  have hd : (fun x => ‖fderiv ℝ (c • f) x‖ ^ 2) =
      fun x => c ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by
    funext x
    rw [fderiv_const_smul (hf.differentiable one_ne_zero x), norm_smul, Real.norm_of_nonneg hc',
      mul_pow]
  refine ⟨c • f, hf.const_smul c, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hc' (hb x).1, (mul_le_mul_of_nonneg_left (hb x).2 hc').trans hmul.le⟩
  · filter_upwards [h₁] with x hx
    rw [Pi.smul_apply, hx, smul_eq_mul, hmul, Pi.one_apply]
  · intro x hx
    filter_upwards [hf₀ _ hx] with y hy
    simp only [Pi.smul_apply, hy, Pi.zero_apply, smul_zero]
  · rw [hd]
    exact hi.const_mul _
  · rw [hd, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg c)).trans ?_
    unfold c
    exact le_of_eq (by field_simp)

/-- The ball containing the cutoff can be chosen inside any prescribed
neighborhood of the puncture while keeping both area and energy small. -/
theorem small_embedded_log_cutoff_in (hs : embedded_surface S) (h₀ : (0 : E) ∈ S)
    (hμ : μ ≤ (surfaceMeasure E).restrict S) {D : Set E} (hD : D ∈ 𝓝 (0 : E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (f : E → ℝ), 0 < r ∧ closedBall 0 r ⊆ D ∧ μ.real (closedBall 0 r) < ε ∧
      ContDiff ℝ 1 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ f =ᶠ[𝓝 0] 1 ∧
      (∀ x ∉ closedBall (0 : E) r, f =ᶠ[𝓝 x] 0) ∧
      Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ ∧
      (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) < ε := by
  obtain ⟨C, _, hc⟩ := embedded_area_growth hs h₀ hμ
  have ht : Tendsto (fun r : ℝ => C * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := C)).mul ((tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).pow 2)
  obtain ⟨s, hs', hsD⟩ := Metric.mem_nhds_iff.mp hD
  obtain ⟨r, ⟨hr, hrs⟩, hc', hr'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hs')).and
    (hc.and (ht.eventually (gt_mem_nhds hε)))).exists
  obtain ⟨A, ha, hA⟩ := embedded_log_cutoff hs h₀ hμ
  obtain ⟨N, hN⟩ := exists_nat_gt (A / ε)
  have hn : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  obtain ⟨f, hf, hb, h₁, hg, hi, he⟩ := hA _ (closedBall_mem_nhds _ hr) N (by exact_mod_cast hn)
  refine ⟨r, f, hr, (closedBall_subset_ball hrs).trans hsD, hc'.trans_lt hr',
    hf, hb, h₁, hg, hi, he.trans_lt ?_⟩
  rw [div_lt_iff₀ hn, mul_comm]
  exact (div_lt_iff₀ hε).mp hN

/-- A cutoff equal to one at the puncture with both arbitrarily small
transition energy and support inside a ball of arbitrarily small area. -/
theorem small_embedded_log_cutoff (hs : embedded_surface S) (h₀ : (0 : E) ∈ S)
    (hμ : μ ≤ (surfaceMeasure E).restrict S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (f : E → ℝ), 0 < r ∧ μ.real (closedBall 0 r) < ε ∧
      ContDiff ℝ 1 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ f =ᶠ[𝓝 0] 1 ∧
      (∀ x ∉ closedBall (0 : E) r, f =ᶠ[𝓝 x] 0) ∧
      Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ ∧
      (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) < ε := by
  obtain ⟨r, f, hr, _, hcut⟩ := small_embedded_log_cutoff_in hs h₀ hμ univ_mem hε
  exact ⟨r, f, hr, hcut⟩

end RemovableSingularityLean.RemovalCriteria
