/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbEdgePath
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform constants for scaled kernels

The bandwidth rescales the supremum and total variation by `1 / J`.
In particular the bounds in the five perturbation estimates can all
be chosen before specifying the center or bandwidth.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {k : ℝ → ℝ} {L J : ℝ}

theorem scaledKernel_support (hs : Function.support k ⊆ Set.Icc (-1) 1) (hJ : 0 < J)
    (L : ℝ) : Function.support (scaledKernel k L J) ⊆ Set.Icc (L - J) (L + J) := by
  intro v hv
  have hh : k ((v - L) / J) ≠ 0 := by
    intro h
    exact hv (by rw [scaledKernel, h, zero_div])
  obtain ⟨hl, hr⟩ := hs hh
  exact ⟨by linarith only [(le_div_iff₀ hJ).mp hl],
    by linarith only [(div_le_iff₀ hJ).mp hr]⟩

theorem scaledKernel_nonneg (hp : ∀ v, 0 ≤ k v) (hJ : 0 < J) (L v : ℝ) :
    0 ≤ scaledKernel k L J v := div_nonneg (hp _) hJ.le

theorem contDiff_scaledKernel (hk : ContDiff ℝ 1 k) (L J : ℝ) :
    ContDiff ℝ 1 (scaledKernel k L J) :=
  (hk.comp ((contDiff_id.sub contDiff_const).div_const J)).div_const J

theorem integral_scaledKernel (hJ : 0 < J) (k : ℝ → ℝ) (L : ℝ) :
    (∫ v, scaledKernel k L J v) = ∫ v, k v := by
  have hs : (∫ v, k ((v - L) / J)) = ∫ v, k (v / J) := by
    simp only [sub_eq_add_neg]
    exact integral_add_right_eq_self (fun v => k (v / J)) (-L)
  unfold scaledKernel
  rw [integral_div, hs, Measure.integral_comp_div, abs_of_pos hJ, smul_eq_mul,
    mul_div_cancel_left₀ _ hJ.ne']

theorem integral_abs_deriv_scaledKernel (hJ : 0 < J) (hk : ContDiff ℝ 1 k) (L : ℝ) :
    (∫ v, |deriv (scaledKernel k L J) v|) = (∫ v, |deriv k v|) / J := by
  have he (v : ℝ) : |deriv (scaledKernel k L J) v| =
      scaledKernel (fun z => |deriv k z|) L J v / J := by
    have hf : HasDerivAt (fun y => y - L) 1 v := (hasDerivAt_id' v).sub_const L
    have hh := hf.div_const J
    have hd := (((hk.differentiable one_ne_zero) _).hasDerivAt.comp v hh).div_const J
    change HasDerivAt (scaledKernel k L J) (deriv k ((v - L) / J) * (1 / J) / J) v at hd
    rw [hd.deriv, abs_div, abs_mul, abs_div, abs_of_pos hJ, abs_one, scaledKernel]
    ring
  simp_rw [he]
  rw [integral_div, integral_scaledKernel hJ]

theorem exists_scaledKernel_bound (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (-1) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L J : ℝ, 0 < J → ∀ v, scaledKernel k L J v ≤ C / J := by
  obtain ⟨C, hC⟩ := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs)
    |>.exists_bound_of_continuous hk
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun _ _ hJ _ => ?_⟩
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans (hC _))) hJ.le

end RemovableSingularityLean.OrderedLine
