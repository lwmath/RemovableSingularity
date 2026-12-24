/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Averaging the second derivative in the sheet separation equation

Analytic step of `gaplemma`, §2. At a fixed base point, the variables
are height and tangential gradient. Segment regularity and pointwise bounds
on the second derivative are inputs from the local geometry.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory
open scoped RealInnerProductSpace

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The averaged Hessian of the integrand in its height and gradient variables. -/
@[expose] noncomputable def gapAverage (L : E → ℝ) (w : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ L) (t • w)

variable {L : E → ℝ} {w : E}

private theorem continuousOn_gap_hessian
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (t • w)) :
    ContinuousOn (fun t : ℝ => fderiv ℝ (fderiv ℝ L) (t • w)) (Set.Icc 0 1) := by
  intro t ht
  have hd : ContDiffAt ℝ 1 (fderiv ℝ L) (t • w) :=
    (hL t ht).fderiv_right le_rfl
  exact ((hd.continuousAt_fderiv one_ne_zero).comp (f := fun s : ℝ => s • w)
    (continuousAt_id.smul continuousAt_const)).continuousWithinAt

theorem gapAverage_apply
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (t • w)) (u v : E) :
    gapAverage L w u v = ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ L) (t • w) u v := by
  have hc := continuousOn_gap_hessian hL
  rw [gapAverage, ContinuousLinearMap.intervalIntegral_apply
    (hc.intervalIntegrable_of_Icc zero_le_one) u,
    ContinuousLinearMap.intervalIntegral_apply
      ((hc.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one) v]

theorem gapAverage_comm
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (t • w)) (u v : E) :
    gapAverage L w u v = gapAverage L w v u := by
  rw [gapAverage_apply hL, gapAverage_apply hL]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  exact ((hL t ht).isSymmSndFDerivAt (by simp)).eq u v

theorem fderiv_sub_zero_eq_gapAverage
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (t • w)) :
    fderiv ℝ L w - fderiv ℝ L 0 = gapAverage L w w := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => fderiv ℝ L (s • w))
        (fderiv ℝ (fderiv ℝ L) (t • w) w) t := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hd : ContDiffAt ℝ 1 (fderiv ℝ L) (t • w) := (hL t ht).fderiv_right le_rfl
    have hw : HasDerivAt (fun s : ℝ => s • w) w t := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const w
    exact (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hw
  have hc := continuousOn_gap_hessian hL
  rw [gapAverage, ContinuousLinearMap.intervalIntegral_apply
    (hc.intervalIntegrable_of_Icc zero_le_one) w, intervalIntegral.integral_eq_sub_of_hasDerivAt h
      ((hc.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one),
    one_smul, zero_smul]

private theorem abs_gapAverage_le {D : ℝ} {u v : E}
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (t • w))
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |fderiv ℝ (fderiv ℝ L) (t • w) u v| ≤ D) :
    |gapAverage L w u v| ≤ D := by
  rw [gapAverage_apply hL, ← Real.norm_eq_abs]
  have h : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ L) (t • w) u v‖ ≤ D := by
    rw [Set.uIoc_of_le zero_le_one]
    intro t ht
    rw [Real.norm_eq_abs]
    exact hb t (Set.Ioc_subset_Icc_self ht)
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

end Segment

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]

/-- The tangential block of the averaged Hessian, represented by an operator on the plane. -/
@[expose] noncomputable def gapP (L : ℝ × T → ℝ) (w : ℝ × T) : T →ₗ[ℝ] T :=
  let i := ContinuousLinearMap.inr ℝ ℝ T
  (InnerProductSpace.toDual ℝ T).symm.toLinearEquiv.toLinearMap.comp
    (((i.precomp ℝ).comp ((gapAverage L w).comp i)).toLinearMap)

/-- The mixed block, represented by a tangent vector. -/
@[expose] noncomputable def gapB (L : ℝ × T → ℝ) (w : ℝ × T) : T :=
  (InnerProductSpace.toDual ℝ T).symm
    ((gapAverage L w (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ T))

/-- The height-height coefficient. -/
@[expose] noncomputable def gapC (L : ℝ × T → ℝ) (w : ℝ × T) : ℝ :=
  gapAverage L w (1, 0) (1, 0)

theorem inner_gapP (L : ℝ × T → ℝ) (w : ℝ × T) (u v : T) :
    ⟪gapP L w u, v⟫ = gapAverage L w (0, u) (0, v) := by
  change ⟪(InnerProductSpace.toDual ℝ T).symm
    ((gapAverage L w (0, u)).comp (ContinuousLinearMap.inr ℝ ℝ T)), v⟫ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

theorem inner_gapB (L : ℝ × T → ℝ) (w : ℝ × T) (v : T) :
    ⟪gapB L w, v⟫ = gapAverage L w (1, 0) (0, v) := by
  rw [gapB, InnerProductSpace.toDual_symm_apply]
  rfl

variable {L : ℝ × T → ℝ} {w : ℝ × T}

theorem gapP_isSymmetric
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (t • w)) :
    (gapP L w).IsSymmetric := by
  intro u v
  rw [real_inner_comm _ u, inner_gapP, inner_gapP, gapAverage_comm hL]

/-- The same mixed coefficient appears in both terms by symmetry of the Hessian. -/
theorem gapAverage_eq_blocks
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (t • w))
    (z : ℝ) (v : T) (ψ : ℝ) (d : T) :
    gapAverage L w (z, v) (ψ, d) =
      ⟪gapP L w v + z • gapB L w, d⟫ + (⟪gapB L w, v⟫ + gapC L w * z) * ψ := by
  have splitPair (a : ℝ) (u : T) : (a, u) = (0, u) + a • ((1, 0) : ℝ × T) := by
    ext <;> simp
  rw [splitPair z v, splitPair ψ d]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, inner_add_left, real_inner_smul_left, inner_gapP, inner_gapB, gapC]
  rw [gapAverage_comm hL (0, v) (1, 0)]
  ring

/-- §2. Subtract the endpoint first variations in an arbitrary test direction. -/
theorem fderiv_sub_zero_eq_gap
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (t • w)) (ψ : ℝ) (d : T) :
    fderiv ℝ L w (ψ, d) - fderiv ℝ L 0 (ψ, d) =
      ⟪gapP L w w.2 + w.1 • gapB L w, d⟫ +
        (⟪gapB L w, w.2⟫ + gapC L w * w.1) * ψ := by
  rw [← sub_apply, fderiv_sub_zero_eq_gapAverage hL]
  exact gapAverage_eq_blocks hL w.1 w.2 ψ d

/-- Averaging on a unit interval preserves the two ellipticity constants. -/
theorem gapP_bounds {m M : ℝ}
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (t • w))
    (hP : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : T,
      m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ L) (t • w) (0, v) (0, v) ∧
      fderiv ℝ (fderiv ℝ L) (t • w) (0, v) (0, v) ≤ M * ‖v‖ ^ 2) (v : T) :
    m * ‖v‖ ^ 2 ≤ ⟪gapP L w v, v⟫ ∧ ⟪gapP L w v, v⟫ ≤ M * ‖v‖ ^ 2 := by
  rw [inner_gapP, gapAverage_apply hL]
  have hi : IntervalIntegrable
      (fun t : ℝ => fderiv ℝ (fderiv ℝ L) (t • w) (0, v) (0, v)) volume 0 1 :=
    (((continuousOn_gap_hessian hL).clm_apply continuousOn_const).clm_apply
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  constructor
  · simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using
      intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_const (c := m * ‖v‖ ^ 2)) hi (fun t ht => (hP t ht v).1)
  · simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using
      intervalIntegral.integral_mono_on zero_le_one hi
        (intervalIntegrable_const (c := M * ‖v‖ ^ 2)) (fun t ht => (hP t ht v).2)

/-- A uniform mixed derivative bound passes to the Riesz representative. -/
theorem norm_gapB_le {D : ℝ}
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (t • w)) (hD : 0 ≤ D)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : T,
      |fderiv ℝ (fderiv ℝ L) (t • w) (1, 0) (0, v)| ≤ D * ‖v‖) :
    ‖gapB L w‖ ≤ D := by
  by_cases hz : gapB L w = 0
  · rwa [hz, norm_zero]
  have hb : |⟪gapB L w, gapB L w⟫| ≤ D * ‖gapB L w‖ := by
    rw [inner_gapB]
    exact abs_gapAverage_le hL (fun t ht => hB t ht (gapB L w))
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hz)

omit [FiniteDimensional ℝ T] in
/-- A uniform bound on the second height derivative passes to its average. -/
theorem abs_gapC_le {N : ℝ}
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (t • w))
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |fderiv ℝ (fderiv ℝ L) (t • w) (1, 0) (1, 0)| ≤ N) :
    |gapC L w| ≤ N :=
  abs_gapAverage_le hL hc

end RemovableSingularityLean.LocalGeometry
