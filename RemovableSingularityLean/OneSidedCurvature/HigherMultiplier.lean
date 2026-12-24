/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherMoll
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multiplying a weak one-form by a Sobolev coefficient

§4. Test the exterior derivative of β against a smooth
approximation of f times the cutoff. Uniform convergence pairs with
the L¹ density of dβ, while strong L² convergence of the two partials
pairs with the coefficients of β. No separate derivatives of the two
components of β are required.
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
local notation "μ" => fun r : ℝ => volume.restrict (B r)

variable {r R : ℝ} {f g ψ : Plane → ℝ} {F β : Fin 2 → Plane → ℝ}

private theorem higher_integrable_weight (hf : ContinuousOn f (K r))
    (hg : IntegrableOn g (B r)) : IntegrableOn (fun x => f x * g x) (B r) :=
  hg.mul_of_top_right (jo_disk_memLp hf ∞)

theorem higher_multiplier_uniform {u : ℕ → Plane → ℝ}
    (hu : ∀ n, ContinuousOn (u n) (K r)) (hf : ContinuousOn f (K r))
    (ht : TendstoUniformlyOn u f atTop (K r)) (hg : IntegrableOn g (B r)) :
    Tendsto (fun n => ∫ x in B r, u n x * g x) atTop (𝓝 (∫ x in B r, f x * g x)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (1 + C) * ‖g x‖)
    (Eventually.of_forall fun n => (higher_integrable_weight (hu n) hg).1)
    ?_ (hg.norm.const_mul _) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with n hn
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have h := ball_subset_closedBall hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_le_norm_sub_add (u n x) (f x)).trans
      (add_le_add (by rw [← dist_eq_norm, dist_comm]; exact (hn x h).le) (hC x h)))
      (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (ht.tendsto_at (ball_subset_closedBall hx)).mul_const _

private theorem higher_multiplier_partial {w : ℕ → Plane → ℝ}
    (hw : ∀ n, MemLp (w n) 2 (μ r)) (hf : MemLp f 2 (μ r)) (hg : MemLp g 2 (μ r))
    (ht : Tendsto (fun n => eLpNorm (w n - f) 2 (μ r)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in B r, g x * w n x) atTop (𝓝 (∫ x in B r, g x * f x)) := by
  have he {b : Plane → ℝ} (hb : MemLp b 2 (μ r)) :
      ⟪hg.toLp g, hb.toLp b⟫ = ∫ x in B r, g x * b x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hb.coeFn_toLp] with x hx hx'
    rw [Real.inner_apply, hx, hx']
  have hu := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' w hw f hf).mpr ht
  simpa only [he] using (tendsto_const_nhds (x := hg.toLp g)).inner (𝕜 := ℝ) hu

private theorem higher_multiplier_limit {u : ℕ → Plane → ℝ}
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hf : ContinuousOn f (K r))
    (ht : TendstoUniformlyOn u f atTop (K r)) (hF : ∀ i, MemLp (F i) 2 (μ r))
    (hd : ∀ i, Tendsto (fun n => eLpNorm (fun x => D (u n) x (e i) - F i x) 2 (μ r))
      atTop (𝓝 0)) (hg : IntegrableOn g (B r)) (hβ : ∀ i, MemLp (β i) 2 (μ r)) :
    Tendsto (fun n => ∫ x in B r, u n x * g x +
      (β 1 x * D (u n) x (e 0) - β 0 x * D (u n) x (e 1))) atTop
      (𝓝 (∫ x in B r, f x * g x + (β 1 x * F 0 x - β 0 x * F 1 x))) := by
  have hD (i) (n) : MemLp (fun x => D (u n) x (e i)) 2 (μ r) :=
    jo_disk_memLp (((hu n).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn 2
  have h₀ := higher_multiplier_uniform (fun n => (hu n).continuous.continuousOn) hf ht hg
  have h₁ := higher_multiplier_partial (hD 0) (hF 0) (hβ 1) (hd 0)
  have h₂ := higher_multiplier_partial (hD 1) (hF 1) (hβ 0) (hd 1)
  have he {a b c : Plane → ℝ} (ha : ContinuousOn a (K r)) (hb : MemLp b 2 (μ r))
      (hc : MemLp c 2 (μ r)) :
      (∫ x in B r, a x * g x + (β 1 x * b x - β 0 x * c x)) =
        (∫ x in B r, a x * g x) + ((∫ x in B r, β 1 x * b x) - ∫ x in B r, β 0 x * c x) := by
    have hi : IntegrableOn (fun x => β 1 x * b x) (B r) := (hβ 1).integrable_mul hb
    have hj : IntegrableOn (fun x => β 0 x * c x) (B r) := (hβ 0).integrable_mul hc
    have hk : IntegrableOn (fun x => β 1 x * b x - β 0 x * c x) (B r) := hi.sub hj
    rw [integral_add (higher_integrable_weight ha hg) hk, integral_sub hi hj]
  rw [he hf (hF 0) (hF 1)]
  exact (h₀.add (h₁.sub h₂)).congr fun n =>
    (he (hu n).continuous.continuousOn (hD 0 n) (hD 1 n)).symm

private theorem higher_multiplier_smooth {u : Plane → ℝ}
    (hrR : r < R) (hu : ContDiff ℝ 1 u)
    (hβ : ∀ i, MemLp (β i) 2 (μ r)) (hg : IntegrableOn g (B r))
    (hβd : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B R →
      (∫ x in B R, φ x * g x) =
        -(∫ x in B R, D φ x (e 0) * β 1 x - D φ x (e 1) * β 0 x))
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (ht : tsupport ψ ⊆ B r) :
    (∫ x in B r, u x * (ψ x * g x + (D ψ x (e 0) * β 1 x - D ψ x (e 1) * β 0 x)) +
      (ψ x * β 1 x * D u x (e 0) - ψ x * β 0 x * D u x (e 1))) = 0 := by
  let φ := ψ * u
  have hc : ContDiff ℝ 1 φ := hψ.mul hu
  have hφ : tsupport φ ⊆ B r := tsupport_mul_subset_left.trans ht
  have hsub : B r ⊆ B R := ball_subset_ball hrR.le
  have hw := hβd φ hc hs.mul_right (hφ.trans hsub)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (mt (@hφ x) hx.2), zero_mul]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
      (fun x hx => by simp [fderiv_of_notMem_tsupport ℝ (mt (@hφ x) hx.2)]),
    eq_neg_iff_add_eq_zero] at hw
  have hi (i j) : IntegrableOn (fun x => D φ x (e i) * β j x) (B r) :=
    (jo_disk_memLp ((hc.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).continuousOn 2).integrable_mul (hβ j)
  have hj : IntegrableOn (fun x => D φ x (e 0) * β 1 x - D φ x (e 1) * β 0 x) (B r) :=
    (hi 0 1).sub (hi 1 0)
  rw [← integral_add (higher_integrable_weight hc.continuous.continuousOn hg) hj] at hw
  refine Eq.trans ?_ hw
  refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
  simp only [φ, fderiv_mul (hψ.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x),
    add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

/-- Weak exterior product rule on each interior disk. The density keeps
the signed order of the horizontal and vertical derivatives. -/
theorem weak_form_multiplier (hr : 0 < r) (hrR : r < R)
    (hf : ContinuousOn f (B R)) (hF : ∀ i, MemLp (F i) 4 (μ R))
    (hwf : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, F i x * ψ x) = -(∫ x in B R, f x * D ψ x (e i)))
    (hβ : ∀ i, MemLp (β i) 4 (μ R)) (hg : IntegrableOn g (B R))
    (hβd : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B R →
      (∫ x in B R, φ x * g x) =
        -(∫ x in B R, D φ x (e 0) * β 1 x - D φ x (e 1) * β 0 x)) :
    (∀ i, MemLp (fun x => f x * β i x) 4 (μ r)) ∧
    IntegrableOn (fun x => F 0 x * β 1 x - F 1 x * β 0 x + f x * g x) (B r) ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, ψ x * (F 0 x * β 1 x - F 1 x * β 0 x + f x * g x)) =
        -(∫ x in B r, D ψ x (e 0) * (f x * β 1 x) - D ψ x (e 1) * (f x * β 0 x)) := by
  have : IsFiniteMeasure (μ r) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hsub : μ r ≤ μ R := Measure.restrict_mono_set _ (ball_subset_ball hrR.le)
  have hc := hf.mono (closedBall_subset_ball hrR)
  have hβ' (i) := (hβ i).mono_measure hsub
  have hb (i) : MemLp (β i) 2 (μ r) := (hβ' i).mono_exponent (by norm_num)
  have hd (i) : MemLp (F i) 2 (μ r) :=
    ((hF i).mono_measure hsub).mono_exponent (by norm_num)
  have hm (i) : MemLp (fun x => f x * β i x) 4 (μ r) :=
    (jo_disk_memLp hc ∞).mul (hβ' i)
  have hg' := hg.mono_set (show B r ⊆ B R from ball_subset_ball hrR.le)
  have hi : IntegrableOn (fun x => F 0 x * β 1 x - F 1 x * β 0 x + f x * g x) (B r) :=
    (((hd 0).integrable_mul (hb 1)).sub ((hd 1).integrable_mul (hb 0))).add
      (higher_integrable_weight hc hg')
  refine ⟨hm, hi, ?_⟩
  intro ψ hψ hs ht
  obtain ⟨u, hu, htU, hdu⟩ := exists_weak_smooth_approximation hr hrR hf hF hwf
  let A := fun x => ψ x * g x + (D ψ x (e 0) * β 1 x - D ψ x (e 1) * β 0 x)
  let X := fun i x => ψ x * β i x
  have hφ (i) : ContinuousOn (fun x => D ψ x (e i)) (K r) :=
    ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  have hA : IntegrableOn A (B r) :=
    (higher_integrable_weight hψ.continuous.continuousOn hg').add
      ((higher_integrable_weight (hφ 0) ((hb 1).integrable (by norm_num))).sub
        (higher_integrable_weight (hφ 1) ((hb 0).integrable (by norm_num))))
  have hX (i) : MemLp (X i) 2 (μ r) :=
    (jo_disk_memLp hψ.continuous.continuousOn ∞).mul (hb i)
  have hlim := higher_multiplier_limit hu hc htU hd (fun i => (hdu i).2) hA hX
  have he : (∫ x in B r, f x * A x + (X 1 x * F 0 x - X 0 x * F 1 x)) = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
      (Eventually.of_forall fun n => ?_)
    exact higher_multiplier_smooth hrR ((hu n).of_le (by simp)) hb hg' hβd hψ hs ht
  have hj : IntegrableOn (fun x => D ψ x (e 0) * (f x * β 1 x) -
      D ψ x (e 1) * (f x * β 0 x)) (B r) :=
    (higher_integrable_weight (hφ 0) ((hm 1).integrable (by norm_num))).sub
      (higher_integrable_weight (hφ 1) ((hm 0).integrable (by norm_num)))
  rw [eq_neg_iff_add_eq_zero, ← integral_add
    (higher_integrable_weight hψ.continuous.continuousOn hi) hj]
  refine Eq.trans ?_ he
  refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
  unfold A X
  ring

end RemovableSingularityLean.OneSidedCurvature
