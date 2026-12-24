/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stationarity across the puncture

Euclidean first variation (§2) and the last step of
the proof of Wulff growth (§3).
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Set Topology Metric
open scoped ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 3)

private noncomputable def bump : ContDiffBump (0 : E) :=
  ⟨1, 3 / 2, zero_lt_one, by norm_num⟩

private noncomputable def cutoff (t : ℝ) : E → ℝ :=
  Function.const E 1 - (bump ∘ (t⁻¹ • (id : E → E)))

private theorem bump_contDiff : ContDiff ℝ 1 (bump : E → ℝ) :=
  bump.contDiff (n := 1)

private theorem cutoff_contDiff (t : ℝ) : ContDiff ℝ 1 (cutoff t) := by
  have hs : ContDiff ℝ 1 (fun y : E => t⁻¹ • id y) := contDiff_id.const_smul t⁻¹
  exact contDiff_const.sub (bump_contDiff.comp hs)

private theorem cutoff_le_one (t : ℝ) (x : E) : ‖cutoff t x‖ ≤ 1 := by
  change ‖1 - bump (t⁻¹ • x)‖ ≤ 1
  rw [Real.norm_of_nonneg (sub_nonneg.mpr bump.le_one)]
  exact sub_le_self _ bump.nonneg

private theorem cutoff_zero {t : ℝ} (ht : 0 < t) {x : E} (hx : x ∈ ball 0 t) :
    cutoff t x = 0 := by
  change 1 - bump (t⁻¹ • x) = 0
  apply sub_eq_zero.mpr
  symm
  apply bump.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  exact (inv_mul_le_iff₀ ht).mpr (by simpa only [bump, mul_one, mem_ball, dist_zero_right]
    using (mem_ball.mp hx).le)

private theorem cutoff_outer {t : ℝ} (ht : 0 < t) {x : E} (hx : x ∉ ball 0 (2 * t)) :
    cutoff t =ᶠ[𝓝 x] 1 := by
  have hx' : 3 / 2 * t < ‖x‖ := by
    rw [mem_ball, dist_zero_right, not_lt] at hx
    linarith only [hx, ht]
  filter_upwards [continuous_norm.continuousAt.eventually (eventually_gt_nhds hx')] with y hy
  change 1 - bump (t⁻¹ • y) = 1
  rw [bump.zero_of_le_dist, sub_zero]
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  exact (le_inv_mul_iff₀ ht).mpr ((mul_comm _ _).trans_le hy.le)

private theorem cutoff_derivative :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : E, ‖fderiv ℝ (cutoff t) x‖ ≤ C / t := by
  obtain ⟨C, hC⟩ := (bump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (bump_contDiff.continuous_fderiv one_ne_zero)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun t ht x => ?_⟩
  have hd : Differentiable ℝ (bump : E → ℝ) := bump_contDiff.differentiable one_ne_zero
  have he : DifferentiableAt ℝ (t⁻¹ • (id : E → E)) x :=
    differentiableAt_id.const_smul _
  have hc : DifferentiableAt ℝ (Function.const E (1 : ℝ)) x := differentiableAt_const _
  unfold cutoff
  rw [fderiv_sub hc ((hd _).comp x he), fderiv_const, Pi.zero_apply,
    zero_sub, norm_neg, fderiv_comp _ (hd _) he, fderiv_const_smul differentiableAt_id, fderiv_id]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hC _) (inv_nonneg.mpr ht.le)

/-- The integrand of the Euclidean first variation in §2.
The sum contracts the columns of the field derivative with those of
G I − n ⊗ DₙG in the standard orthonormal basis. -/
@[expose] noncomputable def firstVariationDensity (G : E → E → ℝ)
    (Y : E → E) (x n : E) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  fderiv ℝ (fun y => G y n) x (Y x) +
    ∑ i, (G x n * inner ℝ (e i) (fderiv ℝ Y x (e i)) -
      inner ℝ n (fderiv ℝ Y x (e i)) * fderiv ℝ (G x) n (e i))

variable {G : E → E → ℝ} {Y : E → E} {x n : E} {B : ℝ}

private theorem firstVariationDensity_bound (hn : ‖n‖ = 1)
    (hg : ‖G x n‖ ≤ B) (hx : ‖fderiv ℝ (fun y => G y n) x‖ ≤ B)
    (hd : ‖fderiv ℝ (G x) n‖ ≤ B) :
    ‖firstVariationDensity G Y x n‖ ≤ B * ‖Y x‖ + 6 * B * ‖fderiv ℝ Y x‖ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i : Fin 3) : ‖e i‖ = 1 := e.orthonormal.1 i
  let L := fderiv ℝ Y x
  have hL (i : Fin 3) : ‖L (e i)‖ ≤ ‖L‖ :=
    (L.le_opNorm _).trans (by rw [he, mul_one])
  have hi {u : E} (hu : ‖u‖ = 1) (i : Fin 3) : ‖inner ℝ u (L (e i))‖ ≤ ‖L‖ :=
    (norm_inner_le_norm _ _).trans (by rw [hu, one_mul]; exact hL i)
  have hB := (norm_nonneg _).trans hg
  refine (norm_add_le _ _).trans (add_le_add
    (((fderiv ℝ (fun y => G y n) x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B * ‖L‖ + ‖L‖ * B)
    (fun i _ => ?_)).trans ?_)
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine add_le_add (mul_le_mul hg (hi (he i) i) (norm_nonneg _) hB)
      (mul_le_mul (hi hn i) ?_ (norm_nonneg _) (norm_nonneg _))
    exact ((fderiv ℝ (G x) n).le_opNorm _).trans (by rw [he, mul_one]; exact hd)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (↑(3 : ℕ) : ℝ) * (B * ‖L‖ + ‖L‖ * B) ≤ 6 * B * ‖L‖
    exact le_of_eq (by ring)

private theorem cutoff_support (t : ℝ) (Y : E → E) :
    tsupport (cutoff t • Y) ⊆ tsupport Y \ {0} := by
  have he : cutoff t • Y =ᶠ[𝓝 (0 : E)] 0 := by
    have hc : Continuous (fun x : E => t⁻¹ • x) := continuous_id.const_smul t⁻¹
    have ht := hc.tendsto 0
    rw [smul_zero] at ht
    filter_upwards [ht.eventually (bump.eventuallyEq_one_of_mem_ball
      (mem_ball_self bump.rIn_pos))] with x hx
    change (1 - bump (t⁻¹ • x)) • Y x = 0
    change bump (t⁻¹ • x) = 1 at hx
    rw [hx, sub_self, zero_smul]
  intro x hx
  refine ⟨tsupport_smul_subset_right (cutoff t) Y hx, ?_⟩
  rintro rfl
  exact notMem_tsupport_iff_eventuallyEq.mpr he hx

private theorem density_eq_outside {t : ℝ} (ht : 0 < t) (hx : x ∉ ball 0 (2 * t)) :
    firstVariationDensity G (cutoff t • Y) x n = firstVariationDensity G Y x n := by
  have he : cutoff t • Y =ᶠ[𝓝 x] Y := by
    filter_upwards [cutoff_outer ht hx] with y hy
    change cutoff t y • Y y = Y y
    rw [show cutoff t y = 1 from hy, one_smul]
  unfold firstVariationDensity
  rw [he.eq_of_nhds, he.fderiv_eq]

private theorem density_error_bound {M D t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hD : 0 ≤ D)
    (hcut : ‖fderiv ℝ (cutoff t) x‖ ≤ D / t)
    (hY : ContDiff ℝ 1 Y) (hy : ‖Y x‖ ≤ M) (hdy : ‖fderiv ℝ Y x‖ ≤ M)
    (hn : ‖n‖ = 1) (hg : ‖G x n‖ ≤ B) (hx : ‖fderiv ℝ (fun y => G y n) x‖ ≤ B)
    (hd : ‖fderiv ℝ (G x) n‖ ≤ B) :
    ‖firstVariationDensity G Y x n - firstVariationDensity G (cutoff t • Y) x n‖ ≤
      ((14 + 6 * D) * B * M) / t := by
  have hB := (norm_nonneg _).trans hg
  have hM := (norm_nonneg _).trans hy
  have hm (v : E) : ‖cutoff t x • v‖ ≤ ‖v‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one _ _)
  have he : ‖fderiv ℝ (cutoff t • Y) x‖ ≤ M + D / t * M := by
    rw [fderiv_smul ((cutoff_contDiff t).differentiable one_ne_zero x)
      (hY.differentiable one_ne_zero x)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one _ _)).trans hdy
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul hcut hy (norm_nonneg _) (div_nonneg hD ht.le)
  refine (norm_sub_le _ _).trans ((add_le_add
    (firstVariationDensity_bound hn hg hx hd)
    (firstVariationDensity_bound hn hg hx hd)).trans ?_)
  have hmul := mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hB
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy hB)
    (mul_le_mul_of_nonneg_left hdy hmul))
    (add_le_add (mul_le_mul_of_nonneg_left ((hm _).trans hy) hB)
      (mul_le_mul_of_nonneg_left he hmul))).trans ?_
  have hle : B * M ≤ B * M / t := (le_div_iff₀ ht).mpr
    (mul_le_of_le_one_right (mul_nonneg hB hM) ht')
  simp only [div_eq_mul_inv] at hle ⊢
  linarith only [hle]

private theorem tendsto_twice :
    Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, eventually_mem_nhdsWithin.mono fun _ ht => mul_pos two_pos ht⟩
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [mul_zero] using ht.const_mul 2

variable {Z : Type*} [MeasurableSpace Z] {V : Measure Z} {P ν : Z → E} {C σ : ℝ}

/-- The error is supported over the shrinking ball. This argument also gives
integrability of the uncut density, before using linearity of the integral. -/
private theorem integral_eq_zero_of_cutoff {f : Z → ℝ} {F : ℝ → Z → ℝ} {A : ℝ}
    (hP : Measurable P) (h0 : ∀ᵐ z ∂V, P z ≠ 0) (hσ : 1 < σ)
    (hpow : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      V (P ⁻¹' ball 0 r) < ∞ ∧ V.real (P ⁻¹' ball 0 r) ≤ C * r ^ σ)
    (hi : ∀ t, Integrable (F t) V ∧ (∫ z, F t z ∂V) = 0)
    (heq : ∀ t, 0 < t → ∀ z, P z ∉ ball 0 (2 * t) → F t z = f z)
    (hA : 0 ≤ A)
    (herr : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂V,
      P z ∈ ball 0 (2 * t) → ‖f z - F t z‖ ≤ A / t) :
    Integrable f V ∧ (∫ z, f z ∂V) = 0 := by
  have hm : AEStronglyMeasurable f V := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
      (fun t => (hi t).1.aestronglyMeasurable) ?_
    filter_upwards [h0] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_nhdsWithin_iff.mp tendsto_twice).1.eventually_lt_const (dist_pos.mpr hz)]
      with t ht ht'
    exact (heq t ht z (not_lt.mpr ht'.le)).symm
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable f V ∧
      ‖∫ z, f z ∂V‖ ≤ A * C * 2 ^ σ * t ^ (σ - 1) := by
    filter_upwards [eventually_mem_nhdsWithin, tendsto_twice.eventually hpow, herr]
      with t ht hp herror
    have ht' : 0 < t := ht
    let S := P ⁻¹' ball 0 (2 * t)
    have hvan : ∀ z ∉ S, (f - F t) z = 0 :=
      fun z hz => sub_eq_zero.mpr (heq t ht' z hz).symm
    have hbound : ∀ᵐ z ∂V.restrict S, ‖(f - F t) z‖ ≤ A / t := by
      filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.preimage hP),
        ae_restrict_of_ae herror] with z hz he
      exact he hz
    have hd : Integrable (f - F t) V :=
      (IntegrableOn.of_bound hp.1 (hm.sub (hi t).1.aestronglyMeasurable).restrict _
        hbound).integrable_of_forall_notMem_eq_zero hvan
    have hf : Integrable f V := by
      simpa only [sub_add_cancel] using hd.add (hi t).1
    refine ⟨hf, ?_⟩
    have hnorm := norm_setIntegral_le_of_norm_le_const_ae hp.1 hbound
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvan, integral_sub' hf (hi t).1,
      (hi t).2, sub_zero] at hnorm
    refine hnorm.trans ((mul_le_mul_of_nonneg_left hp.2 (div_nonneg hA ht'.le)).trans ?_)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht'.le,
      Real.rpow_sub_one ht'.ne']
    exact le_of_eq (by ring)
  obtain ⟨_, hf, _⟩ := hb.exists
  refine ⟨hf, norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
  have hpos := sub_pos.mpr hσ
  have ht := (Real.continuousAt_rpow_const 0 (σ - 1) (.inr hpos.le)).tendsto
  have hl := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ht).const_mul (A * C * 2 ^ σ)
  rw [Real.zero_rpow hpos.ne', mul_zero] at hl
  exact ge_of_tendsto hl (hb.mono fun _ h => h.2)

/-- Extension by zero mass at the origin preserves Euclidean stationarity.
The measure may carry both position and plane, with position projection P and
a representative unit normal ν. The power bound has the mass and finiteness
form supplied by the Wulff comparison. Only local H1 and first derivative
bounds are used in this step. -/
theorem stationary_across_puncture
    (hP : Measurable P) (h0 : ∀ᵐ z ∂V, P z ≠ 0) (hn : ∀ᵐ z ∂V, ‖ν z‖ = 1)
    (hσ : 1 < σ)
    (hpow : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      V (P ⁻¹' (ball 0 r \ {0})) < ∞ ∧ V.real (P ⁻¹' (ball 0 r \ {0})) ≤ C * r ^ σ)
    {R : ℝ} (hR : 0 < R)
    (hG : ∀ x ∈ ball (0 : E) R, ∀ n : E, ‖n‖ = 1 →
      ‖G x n‖ ≤ B ∧ ‖fderiv ℝ (fun y => G y n) x‖ ≤ B ∧ ‖fderiv ℝ (G x) n‖ ≤ B)
    (hstat : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X →
      tsupport X ⊆ ball 0 1 \ {0} →
      Integrable (fun z => firstVariationDensity G X (P z) (ν z)) V ∧
        (∫ z, firstVariationDensity G X (P z) (ν z) ∂V) = 0)
    (hY : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y) (hs : tsupport Y ⊆ ball 0 1) :
    Integrable (fun z => firstVariationDensity G Y (P z) (ν z)) V ∧
      (∫ z, firstVariationDensity G Y (P z) (ν z) ∂V) = 0 := by
  have hballs : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      V (P ⁻¹' ball 0 r) < ∞ ∧ V.real (P ⁻¹' ball 0 r) ≤ C * r ^ σ := by
    filter_upwards [hpow] with r hr
    have he : P ⁻¹' ball 0 r =ᵐ[V] P ⁻¹' (ball 0 r \ {0}) := by
      apply eventuallyEqSet_iff.mpr
      filter_upwards [h0] with z hz
      exact ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩
    rw [measure_congr he, measureReal_congr he]
    exact hr
  obtain ⟨D, hD, hd⟩ := cutoff_derivative
  obtain ⟨M₁, hm₁⟩ := hc.exists_bound_of_continuous hY.continuous
  obtain ⟨M₂, hm₂⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hY.continuous_fderiv one_ne_zero)
  let M := max M₁ M₂
  have hM : 0 ≤ M := (norm_nonneg _).trans ((hm₁ 0).trans (le_max_left _ _))
  have hB : 0 ≤ B := (norm_nonneg _).trans
    (hG 0 (mem_ball_self hR) _ ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0)).1
  let F := fun t z => firstVariationDensity G (cutoff t • Y) (P z) (ν z)
  refine integral_eq_zero_of_cutoff (F := F) (A := (14 + 6 * D) * B * M)
    hP h0 hσ hballs ?_ ?_ (by positivity) ?_
  · intro t
    exact hstat _ ((cutoff_contDiff t).smul hY) hc.smul_left
      ((cutoff_support t Y).trans (sdiff_subset_sdiff_left hs))
  · exact fun _ ht _ hx => density_eq_outside ht hx
  · filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
      (tendsto_nhdsWithin_iff.mp tendsto_twice).1.eventually_lt_const hR] with t ht ht' hr
    filter_upwards [hn] with z hz
    intro hx
    obtain ⟨hg, hdx, hdn⟩ := hG _ (ball_subset_ball hr.le hx) _ hz
    exact density_error_bound ht ht'.le hD (hd t ht _) hY
      ((hm₁ _).trans (le_max_left _ _)) ((hm₂ _).trans (le_max_right _ _)) hz hg hdx hdn

end RemovableSingularityLean.RemovalCriteria
