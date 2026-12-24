/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.CriticalCut
public import RemovableSingularityLean.FiniteGenus.Sard
public import RemovableSingularityLean.FiniteGenus.Collar

/-!
# Index estimate for a regular signed cut

§3. Use the actual boundary critical set, the actual
critical points on the cut, and the zero set of the collar field.
These two counts are used before identifying the actual windings.
They do not assign an Euler characteristic.
-/

public section

open Set Metric Topology Filter

namespace RemovableSingularityLean.FiniteGenus

variable {X Y : Type*}

/-- On the rounded boundary the inward normals inject into the original
critical set. No extension of the boundary parametrization to the
entire surface is needed. -/
theorem inward_count {B : Set X} (hb : B.Finite) {T N : Y → ℝ} (j : Y → X)
    (hj : InjOn j {y | T y = 0 ∧ N y = -1})
    (hi : ∀ y, T y = 0 → N y = -1 → j y ∈ B) :
    {y | T y = 0 ∧ N y = -1}.Finite ∧ {y | T y = 0 ∧ N y = -1}.ncard ≤ B.ncard := by
  have hs : j '' {y | T y = 0 ∧ N y = -1} ⊆ B := by
    rintro _ ⟨y, hy, rfl⟩
    exact hi y hy.1 hy.2
  exact ⟨Finite.of_finite_image (hb.subset hs) hj,
    hj.ncard_image.symm.le.trans (ncard_le_ncard hs hb)⟩

/-- Each negative determinant gives exactly one negative term, including
when the set of interior zeros is empty. -/
theorem sum_negative_signs {A : Set X} (ha : A.Finite) {J : X → ℝ}
    (hj : ∀ x ∈ A, J x < 0) :
    ∑ x ∈ ha.toFinset, determinant_sign (J x) = -(A.ncard : ℤ) := by
  have he : ∑ x ∈ ha.toFinset, determinant_sign (J x) = ∑ _x ∈ ha.toFinset, (-1 : ℤ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := hj _ (ha.mem_toFinset.mp hx)
    simp only [determinant_sign, ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
  rw [he, Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card _ ha]
  ring

end RemovableSingularityLean.FiniteGenus
