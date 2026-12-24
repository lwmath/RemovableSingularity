/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elliptic averaging kernels

§2. Freeze a symmetric planar coefficient matrix.
Its adjugate determines the level ellipses of a smooth compact kernel.
The two first moment kernels have zero curl.
-/

public section

namespace RemovableSingularityLean.LocalGeometry.GraphBound

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {ν K : ℝ} {a : Fin 3 → ℝ} {z : E}

/-- Entries 00, 01 and 11 of a symmetric planar matrix. -/
@[expose] def coeff (a : Fin 3 → ℝ) : Mat :=
  !![a 0, a 1; a 1, a 2]

@[expose] def determinant (a : Fin 3 → ℝ) : ℝ := a 0 * a 2 - a 1 ^ 2

/-- Adjugate acting on the displacement. -/
@[expose] def adj (a : Fin 3 → ℝ) (z : E) (i : Fin 2) : ℝ :=
  if i = 0 then a 2 * z 0 - a 1 * z 1 else a 0 * z 1 - a 1 * z 0

@[expose] def quad (a : Fin 3 → ℝ) (z : E) : ℝ := z 0 * adj a z 0 + z 1 * adj a z 1

@[expose] noncomputable def kernel (ν : ℝ) (a : Fin 3 → ℝ) (z : E) : ℝ :=
  expNegInvGlue (ν - quad a z)

@[expose] noncomputable def moment (ν : ℝ) (a : Fin 3 → ℝ) (i : Fin 2) (z : E) : ℝ :=
  kernel ν a z * adj a z i

private theorem proj_eq (x : E) (i : Fin 2) : x i = EuclideanSpace.proj i x := rfl

theorem kernel_smooth (ν : ℝ) :
    ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ) × E => kernel ν p.1 p.2) := by
  apply expNegInvGlue.contDiff.comp
  unfold quad adj
  simp only [↓reduceIte, one_ne_zero]
  simp only [proj_eq]
  fun_prop

theorem moment_smooth (ν : ℝ) (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ) × E => moment ν p.1 i p.2) := by
  apply (kernel_smooth ν).mul
  unfold adj
  simp only [proj_eq]
  split <;> fun_prop

theorem kernel_cd (ν : ℝ) (a : Fin 3 → ℝ) : ContDiff ℝ ∞ (kernel ν a) :=
  (kernel_smooth ν).comp (contDiff_const.prodMk contDiff_id)

theorem moment_cd (ν : ℝ) (a : Fin 3 → ℝ) (i : Fin 2) : ContDiff ℝ ∞ (moment ν a i) :=
  (moment_smooth ν i).comp (contDiff_const.prodMk contDiff_id)

theorem norm_sq_plane (v : E) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]

theorem quad_lower (ha : ∀ v : E,
    ν * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, coeff a i j * v i * v j) (z : E) :
    ν * ‖z‖ ^ 2 ≤ quad a z := by
  have h := ha !₂[z 1, -z 0]
  rw [norm_sq_plane] at h ⊢
  simp [Fin.sum_univ_two, coeff] at h
  simp [quad, adj]
  linarith only [h]

theorem det_lower (hν : 0 < ν)
    (ha : ∀ v : E, ν * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, coeff a i j * v i * v j) :
    ν ^ 2 ≤ determinant a := by
  have h := ha !₂[1, 0]
  have h' := ha !₂[-a 1, a 0]
  rw [norm_sq_plane] at h h'
  simp [Fin.sum_univ_two, coeff] at h h'
  have hp : 0 < a 0 := hν.trans_le h
  apply le_of_mul_le_mul_left _ hp
  unfold determinant
  nlinarith only [h', mul_nonneg hν.le (sq_nonneg (a 1)),
    mul_nonneg (mul_nonneg hν.le hp.le) (sub_nonneg.mpr h)]

theorem kernel_support (hν : 0 < ν)
    (ha : ∀ z, ν * ‖z‖ ^ 2 ≤ quad a z) :
    tsupport (kernel ν a) ⊆ closedBall (0 : E) 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have h : 0 < ν - quad a z := lt_of_not_ge fun h => hz (expNegInvGlue.zero_of_nonpos h)
  rw [mem_closedBall_zero_iff]
  by_contra! h'
  have h1 : 1 < ‖z‖ ^ 2 := one_lt_pow₀ h' (by decide)
  nlinarith [ha z]

theorem moment_support (hν : 0 < ν)
    (ha : ∀ z, ν * ‖z‖ ^ 2 ≤ quad a z) (i : Fin 2) :
    tsupport (moment ν a i) ⊆ closedBall (0 : E) 1 :=
  Set.Subset.trans tsupport_mul_subset_left (kernel_support hν ha)

theorem kernel_mass_pos (hν : 0 < ν)
    (ha : ∀ z, ν * ‖z‖ ^ 2 ≤ quad a z) : 0 < ∫ z, kernel ν a z := by
  refine (kernel_cd ν a).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (kernel_support hν ha))
    (fun z => expNegInvGlue.nonneg _) (x := 0) ?_
  simpa [kernel, quad] using (expNegInvGlue.pos_of_pos hν).ne'

private theorem moment_deriv (ν : ℝ) (a : Fin 3 → ℝ) (z : E) (i j : Fin 2) :
    D (moment ν a i) z (e j) =
    deriv expNegInvGlue (ν - quad a z) * (-2 * adj a z j) * adj a z i +
      kernel ν a z * adj a (e j) i := by
  let p := fun i : Fin 2 => (EuclideanSpace.proj i : E →L[ℝ] ℝ)
  let L : Fin 2 → E →L[ℝ] ℝ := fun k =>
    if k = 0 then a 2 • p 0 - a 1 • p 1 else a 0 • p 1 - a 1 • p 0
  have ha (k : Fin 2) (y : E) : L k y = adj a y k := by
    unfold L adj
    split <;> rfl
  have hd (k : Fin 2) : HasFDerivAt (fun y => adj a y k) (L k) z := by
    simp_rw [← ha]
    exact (L k).hasFDerivAt
  have hq := (((p 0).hasFDerivAt (x := z)).mul (hd 0)).add
    (((p 1).hasFDerivAt (x := z)).mul (hd 1))
  have hg := (expNegInvGlue.contDiff (n := ⊤)).differentiable (by simp) (ν - quad a z)
  have hc := (hg.hasDerivAt.comp_hasFDerivAt z (hq.const_sub ν)).mul (hd i)
  unfold moment kernel
  erw [hc.fderiv]
  simp only [add_apply, neg_apply,
    smul_apply, smul_eq_mul, ha]
  have hp (k) (v) : p k v = v k := rfl
  simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, hp]
  fin_cases j <;> simp [quad, adj, EuclideanSpace.basisFun_apply]
    <;> ring

theorem moment_curl (ν : ℝ) (a : Fin 3 → ℝ) (z : E) :
    D (moment ν a 0) z (e 1) = D (moment ν a 1) z (e 0) := by
  rw [moment_deriv, moment_deriv]
  simp [adj, EuclideanSpace.basisFun_apply]
  ring

end RemovableSingularityLean.LocalGeometry.GraphBound
