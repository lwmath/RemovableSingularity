/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CollarSeam
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax

/-!
# Realizing the collared cut by a level set

§3. Place the base at height `-√(-g x)` and the strip at
its original nonnegative height. The two pieces meet at height zero.
Clipping the height at zero recovers the collared cut, and a single
continuous formula lifts it back to the level set.
-/

public section

open Set

namespace RemovableSingularityLean.FiniteGenus

/-- The extra coordinate contributes a square only below the seam. -/
@[expose] noncomputable def foldLevel (g : E3 → ℝ) (z : E3 × ℝ) : ℝ :=
  g z.1 + (min z.2 0) ^ 2

/-- The zero level over the surface, cut off at the outer rim of the strip. -/
@[expose] def foldedCut (S : Set E3) (g : E3 → ℝ) : Set (E3 × ℝ) :=
  {z | z.1 ∈ S ∧ foldLevel g z = 0 ∧ z.2 ≤ 1}

/-- Return the negative part of the level set to the base at height zero. -/
@[expose] noncomputable def foldBack (z : E3 × ℝ) : E3 × ℝ :=
  (z.1, max z.2 0)

variable {S : Set E3} {g : E3 → ℝ} {z : E3 × ℝ}

local notation "D" => (Set.ofPred fun y : E3 => y ∈ S ∧ g y ≤ 0)
local notation "Y" => (Set.ofPred fun y : E3 => y ∈ S ∧ g y = 0)
local notation "M" => collaredCut D Y

theorem foldedCut_fst (hz : z ∈ foldedCut S g) : z.1 ∈ D := by
  have he : g z.1 = -(min z.2 0) ^ 2 := eq_neg_of_add_eq_zero_left hz.2.1
  exact ⟨hz.1, he.le.trans (neg_nonpos.mpr (sq_nonneg _))⟩

theorem foldedCut_edge (hz : z ∈ foldedCut S g) (ha : 0 ≤ z.2) : z.1 ∈ Y := by
  have he := hz.2.1
  rw [foldLevel, min_eq_right ha, sq, zero_mul, add_zero] at he
  exact ⟨hz.1, he⟩

theorem foldBack_mem (hz : z ∈ foldedCut S g) : foldBack z ∈ M := by
  rcases le_total z.2 0 with ha | ha
  · exact Or.inl ⟨foldedCut_fst (z := z) hz, max_eq_right ha⟩
  · exact Or.inr ⟨foldedCut_edge (z := z) hz ha, le_max_right _ _, max_le hz.2.2 zero_le_one⟩

variable (S g) in
theorem foldBack_mapsTo : MapsTo foldBack (foldedCut S g) M :=
  fun _ hz => foldBack_mem hz

theorem foldBack_continuous : Continuous foldBack :=
  continuous_fst.prodMk (continuous_snd.max continuous_const)

private theorem foldLift_spec (hz : z ∈ M) :
    (z.1, z.2 - √(-g z.1)) ∈ foldedCut S g ∧ foldBack (z.1, z.2 - √(-g z.1)) = z := by
  rcases hz with h | h
  · have ha : z.2 = 0 := h.2
    have hn : z.2 - √(-g z.1) ≤ 0 := sub_nonpos.mpr (ha.le.trans (Real.sqrt_nonneg _))
    refine ⟨⟨h.1.1, ?_, hn.trans zero_le_one⟩, Prod.ext rfl ((max_eq_right hn).trans ha.symm)⟩
    change g z.1 + min (z.2 - √(-g z.1)) 0 ^ 2 = 0
    rw [min_eq_left hn, ha, zero_sub, neg_sq, Real.sq_sqrt (neg_nonneg.mpr h.1.2), add_neg_cancel]
  · have hg : g z.1 = 0 := h.1.2
    rw [hg, neg_zero, Real.sqrt_zero, sub_zero]
    refine ⟨⟨h.1.1, ?_, h.2.2⟩, Prod.ext rfl (max_eq_left h.2.1)⟩
    change g z.1 + min z.2 0 ^ 2 = 0
    rw [hg, min_eq_right h.2.1, sq, zero_mul, zero_add]

theorem foldLift_mem (hz : z ∈ M) :
    (z.1, z.2 - √(-g z.1)) ∈ foldedCut S g :=
  (foldLift_spec hz).1

theorem foldBack_foldLift (hz : z ∈ M) : foldBack (z.1, z.2 - √(-g z.1)) = z :=
  (foldLift_spec hz).2

theorem foldLift_foldBack (hz : z ∈ foldedCut S g) :
    ((foldBack z).1, (foldBack z).2 - √(-g (foldBack z).1)) = z := by
  have he : g z.1 = -(min z.2 0) ^ 2 := eq_neg_of_add_eq_zero_left hz.2.1
  refine Prod.ext rfl ?_
  change max z.2 0 - √(-g z.1) = z.2
  rw [he, neg_neg, Real.sqrt_sq_eq_abs, abs_of_nonpos (min_le_right _ _),
    sub_neg_eq_add, max_add_min, add_zero]

/-- Clipping and lifting identify the level set with the collared cut,
including the seam and the outer rim. -/
@[expose] noncomputable def foldedCutHomeomorph (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x) :
    foldedCut S g ≃ₜ M where
  toFun z := ⟨foldBack z.val, foldBack_mem z.property⟩
  invFun z := ⟨(z.val.1, z.val.2 - √(-g z.val.1)), foldLift_mem z.property⟩
  left_inv z := Subtype.ext (foldLift_foldBack z.property)
  right_inv z := Subtype.ext (foldBack_foldLift z.property)
  continuous_toFun := (foldBack_continuous.comp continuous_subtype_val).subtype_mk
    (fun z => foldBack_mem z.property)
  continuous_invFun := by
    have hc : Continuous (fun z : M => g z.val.1) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      have hx : z.val.1 ∈ D := z.property.elim (fun h => h.1) (fun h => ⟨h.1.1, h.1.2.le⟩)
      exact (hg _ hx).continuousAt.comp (f := fun z : M => z.val.1)
        continuous_subtype_val.fst.continuousAt
    exact (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.sub hc.neg.sqrt)).subtype_mk
      (fun z => foldLift_mem z.property)

theorem foldedCutHomeomorph_apply (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x) (z : foldedCut S g) :
    (foldedCutHomeomorph hg z).val = foldBack z.val := rfl

theorem foldedCutHomeomorph_symm_apply (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x) (z : M) :
    ((foldedCutHomeomorph hg).symm z).val = (z.val.1, z.val.2 - √(-g z.val.1)) := rfl

end RemovableSingularityLean.FiniteGenus
