/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusCut
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A radial cutoff at the terminal curve

§7. The derivative of the cutoff has total mass one
on each ray. It samples the continuous field at the terminal point.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology IntrinsicFlux
open scoped ContDiff

/-- Derivative with respect to the distance from the terminal point. -/
@[expose] noncomputable def bandMomentKernel (l : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ((n:ℝ)+1)/l * deriv fluxRadiusCut ((((n:ℝ)+1)/l)*u)

theorem band_moment_kernel {l T : ℝ} (hl : 0 < l) (ht : 2*l ≤ T) (n : ℕ) :
    let k := bandMomentKernel l n
    Continuous k ∧ (∀ u, 0 ≤ k u) ∧ (∀ u, l ≤ ((n:ℝ)+1)*u → k u = 0) ∧
    (∫ t in l..T, k (T-t)) = 1 := by
  intro k
  let a := ((n:ℝ)+1)/l
  have ha : 0 < a := by unfold a; positivity
  have hm : Monotone fluxRadiusCut := fun _ _ h =>
    smoothTransition.monotone (sub_le_sub (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)) le_rfl)
  have hc : ContDiff ℝ 1 fluxRadiusCut := flux_radius_cut.1.of_le (by simp)
  have hk : Continuous k :=
    continuous_const.mul (hc.continuous_deriv_one.comp (continuous_const.mul continuous_id))
  have he (u) (hu : l ≤ ((n:ℝ)+1)*u) : fluxRadiusCut (a*u) = 1 := by
    refine flux_radius_cut.2.2.2.1 _ (le_trans (by norm_num : (3:ℝ)/4 ≤ 1) ?_)
    unfold a
    rw [div_mul_eq_mul_div,le_div_iff₀ hl,one_mul]
    exact hu
  refine ⟨hk,fun _ => mul_nonneg ha.le hm.deriv_nonneg,?_,?_⟩
  · intro u hu
    have hz : deriv fluxRadiusCut (a*u) = 0 :=
      IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x =>
        (flux_radius_cut.2.1 x).2.trans_eq (he u hu).symm)
    change a * deriv fluxRadiusCut (a*u) = 0
    rw [hz,mul_zero]
  have hi : IntervalIntegrable (fun t => k (T-t)) volume l T :=
    (hk.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hd (t) : HasDerivAt (fun z => -fluxRadiusCut (a*(T-z))) (k (T-t)) t := by
    have hg : HasDerivAt (fun z => a*(T-z)) (a * (0-1)) t :=
      ((hasDerivAt_const _ _).sub (hasDerivAt_id' _)).const_mul _
    have hv := (((hc.differentiable one_ne_zero) (a*(T-t))).hasDerivAt.comp t hg).neg
    convert hv using 1
    · rfl
    change a * deriv fluxRadiusCut (a*(T-t)) = _
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi,sub_self,mul_zero,
    flux_radius_cut.2.2.1 0 (by norm_num),he _ (by
      linarith only [ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (show 0 ≤ T-l by linarith only [ht,hl])])]
  ring

theorem band_moment_kernel_limit {l T : ℝ} (hl : 0 < l) (ht : 2*l ≤ T)
    {A : ℝ → ℝ} (ha : ContinuousOn A (Icc l T)) :
    Tendsto (fun n => ∫ t in l..T, bandMomentKernel l n (T-t) * A t) atTop (𝓝 (A T)) := by
  have hlt : l ≤ T := by linarith only [ht,hl]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
    (ha T (right_mem_Icc.mpr hlt)) (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := exists_nat_gt (l/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  let k := bandMomentKernel l n
  obtain ⟨hc,hnn,hz,hint⟩ := band_moment_kernel hl ht n
  have hk : ContinuousOn (fun t => k (T-t)) (Icc l T) :=
    (hc.comp (continuous_const.sub continuous_id)).continuousOn
  have hi (a : ℝ) : IntervalIntegrable (fun t => k (T-t) * a) volume l T :=
    (hk.mul continuousOn_const).intervalIntegrable_of_Icc hlt
  have he (a : ℝ) : (∫ t in l..T, k (T-t) * a) = a := by
    rw [intervalIntegral.integral_mul_const,hint,one_mul]
  have hi' : IntervalIntegrable (fun t => k (T-t) * A t) volume l T :=
    (hk.mul ha).intervalIntegrable_of_Icc hlt
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  calc
    _ = |∫ t in l..T, k (T-t) * A t - k (T-t) * A T| := by
      rw [intervalIntegral.integral_sub hi' (hi _),he]
    _ ≤ ∫ t in l..T, |k (T-t) * A t - k (T-t) * A T| :=
      intervalIntegral.abs_integral_le_integral_abs hlt
    _ ≤ ∫ t in l..T, k (T-t) * (ε/2) := by
      refine intervalIntegral.integral_mono_on hlt (hi'.sub (hi _)).abs (hi _) ?_
      intro t h
      rw [← mul_sub,abs_mul,abs_of_nonneg (hnn _)]
      by_cases hnear : dist t T < δ
      · exact mul_le_mul_of_nonneg_left
          ((Real.dist_eq _ _).symm.trans_le (hd h hnear).le) (hnn _)
      have hd' : δ ≤ T-t := by
        rwa [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.2),not_lt] at hnear
      have hN' : l ≤ ((n:ℝ)+1)*δ :=
        (div_le_iff₀ hδ).mp (hN.le.trans ((Nat.cast_le.mpr hn).trans
          (le_add_of_nonneg_right zero_le_one)))
      change k (T-t) * _ ≤ k (T-t) * _
      rw [show k (T-t) = 0 from hz _ (hN'.trans (mul_le_mul_of_nonneg_left hd' (by positivity))),
        zero_mul,zero_mul]
    _ = ε/2 := he _

end RemovableSingularityLean.Weights
