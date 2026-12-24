/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.Saddles
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# The outgoing collar field

§3. In coordinates tangent and outward normal to the
rounded boundary, the interpolating field agrees with the normalized
field on the seam and points directly out at the far end. Its zeros
occur at the inward normals, where the tangential derivative gives
the determinant in the collar coordinates.
-/

@[expose] public section

open Set Filter Topology

namespace RemovableSingularityLean.FiniteGenus

variable {Y : Type*}

/-- Extend a unit boundary field across the product collar. -/
noncomputable def collar_field (T N : Y → ℝ) (z : Y × ℝ) : ℝ × ℝ :=
  ((1 - z.2) * T z.1, (1 - z.2) * N z.1 + z.2)

variable {T N : Y → ℝ}

theorem collar_field_seam (y : Y) : collar_field T N (y, 0) = (T y, N y) := by
  simp [collar_field]

theorem collar_field_outward (y : Y) : collar_field T N (y, 1) = (0, 1) := by
  simp [collar_field]

theorem collar_field_continuous [TopologicalSpace Y] (ht : Continuous T) (hn : Continuous N) :
    Continuous (collar_field T N) := by
  unfold collar_field
  fun_prop

theorem collar_field_zero (hunit : ∀ y, T y ^ 2 + N y ^ 2 = 1) (z : Y × ℝ) :
    collar_field T N z = 0 ↔ T z.1 = 0 ∧ N z.1 = -1 ∧ z.2 = 1 / 2 := by
  rw [← collar_zero_iff (hunit z.1)]
  exact Prod.ext_iff

/-- All the zeros are accounted for by the inward points, with no
finiteness requirement on the remainder of the boundary. -/
theorem collar_field_finite_zeros (hunit : ∀ y, T y ^ 2 + N y ^ 2 = 1)
    {B : Set Y} (hb : B.Finite) (hi : ∀ y, T y = 0 → N y = -1 → y ∈ B) :
    {z | collar_field T N z = 0}.Finite ∧
      {z | collar_field T N z = 0}.ncard ≤ B.ncard := by
  let f : Y → Y × ℝ := fun y => (y, 1/2)
  have he : {z | collar_field T N z = 0} ⊆ f '' B := by
    intro z hz
    obtain ⟨ht, hn, ha⟩ := (collar_field_zero hunit z).mp hz
    exact ⟨z.1, hi z.1 ht hn, Prod.ext rfl ha.symm⟩
  exact ⟨(hb.image _).subset he, (ncard_le_ncard he (hb.image _)).trans (ncard_image_le hb)⟩

/-- In a boundary parameter the two columns are the tangential and
outward derivatives, in that order. -/
noncomputable def collar_matrix (t n : ℝ → ℝ) (s a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let D := fderiv ℝ (collar_field t n) (s, a)
  !![(D (1, 0)).1, (D (0, 1)).1; (D (1, 0)).2, (D (0, 1)).2]

/-- At a zero the off-diagonal entry in the first row vanishes.
The diagonal entries are half the tangential derivative and two. -/
theorem collar_matrix_at_zero {t n : ℝ → ℝ} {s a : ℝ}
    (ht : DifferentiableAt ℝ t s) (hn : DifferentiableAt ℝ n s)
    (hu : t s ^ 2 + n s ^ 2 = 1) (hz : collar_field t n (s, a) = 0) :
    DifferentiableAt ℝ (collar_field t n) (s, a) ∧
      (collar_matrix t n s a).det = deriv t s := by
  obtain ⟨hts, hns, ha⟩ := (collar_zero_iff hu (a := a)).mp (Prod.ext_iff.mp hz)
  have h₁ := (show HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, a) from hasFDerivAt_fst)
  have h₂ := (show HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, a) from hasFDerivAt_snd)
  have h := ((h₂.const_sub 1).mul (ht.hasFDerivAt.comp (s, a) h₁)).prodMk
    (((h₂.const_sub 1).mul (hn.hasFDerivAt.comp (s, a) h₁)).add h₂)
  refine ⟨h.differentiableAt, ?_⟩
  unfold collar_matrix
  rw [show fderiv ℝ (collar_field t n) (s, a) = _ from h.fderiv, Matrix.det_fin_two]
  simp [hts, hns, ha]
  ring

/-- Multiplication by a differentiable nonvanishing factor preserves
a simple zero. This applies when normalizing the field along the seam. -/
theorem simple_zero_after_normalization {f q : ℝ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hq : DifferentiableAt ℝ q s)
    (hz : f s = 0) (hn : q s ≠ 0) (hd : deriv f s ≠ 0) :
    deriv (fun x => f x * q x) s ≠ 0 := by
  rw [deriv_fun_mul hf hq, hz, zero_mul, add_zero]
  exact mul_ne_zero hd hn

/-- Derivative criterion for every zero in the collar, using any regular
boundary parameter centered at the corresponding point. -/
theorem simple_collar_zero {z : Y × ℝ} (hunit : ∀ y, T y ^ 2 + N y ^ 2 = 1)
    (hz : collar_field T N z = 0)
    {γ : ℝ → Y} (hγ : γ 0 = z.1)
    (ht : DifferentiableAt ℝ (T ∘ γ) 0) (hn : DifferentiableAt ℝ (N ∘ γ) 0)
    (hs : deriv (T ∘ γ) 0 ≠ 0) :
    DifferentiableAt ℝ (collar_field (T ∘ γ) (N ∘ γ)) (0, z.2) ∧
      (collar_matrix (T ∘ γ) (N ∘ γ) 0 z.2).det ≠ 0 := by
  have he : collar_field (T ∘ γ) (N ∘ γ) (0, z.2) = 0 := by
    simpa only [collar_field, Function.comp_apply, hγ] using hz
  obtain ⟨hd, hd'⟩ := collar_matrix_at_zero ht hn (hunit (γ 0)) he
  exact ⟨hd, hd'.trans_ne hs⟩

/-- A determinant contributes its sign at a nondegenerate zero. The
use of this number as a topological index requires the local index theorem. -/
noncomputable def determinant_sign (d : ℝ) : ℤ :=
  if 0 < d then 1 else if d < 0 then -1 else 0

/-- §3. Bound the total contribution of the actual zero set
of the interpolating field, for either sign of each determinant. -/
theorem sum_collar_sign_le (hunit : ∀ y, T y ^ 2 + N y ^ 2 = 1)
    {B : Set Y} (hb : B.Finite) (hi : ∀ y, T y = 0 → N y = -1 → y ∈ B)
    (J : Y × ℝ → ℝ) :
    let C := (collar_field_finite_zeros hunit hb hi).1.toFinset
    ∑ z ∈ C, determinant_sign (J z) ≤ (B.ncard : ℤ) := by
  intro C
  have hn : C.card ≤ B.ncard := by
    rw [show C.card = _ from (ncard_eq_toFinset_card _ (collar_field_finite_zeros hunit hb hi).1).symm]
    exact (collar_field_finite_zeros hunit hb hi).2
  calc
    ∑ z ∈ C, determinant_sign (J z) ≤ ∑ _z ∈ C, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro z _
      unfold determinant_sign
      split_ifs <;> norm_num
    _ = (C.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := Int.ofNat_le.mpr hn

end RemovableSingularityLean.FiniteGenus

end
