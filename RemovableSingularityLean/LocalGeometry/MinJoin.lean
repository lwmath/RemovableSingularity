/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinBranch
import RemovableSingularityLean.LocalGeometry.MinSeedSpeed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Reversal and concatenation of unit speed rays

§2 of `p:flow`. Reversal changes the sign of the velocity. At a join
with matching velocities, the two phase curves have the same value and
their one-sided derivatives are both given by the spray there.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ} {K : Set E} {x y w : E} {z z' : ℝ → E × E} {a b : ℝ}

/-- Reversing a unit ray preserves its speed and interchanges its endpoints. -/
theorem reverse_unit_ray (hz : IsUnitGraphRay u K x y a z) :
    IsUnitGraphRay u K y x a (fun t => ((z (a - t)).1, -(z (a - t)).2)) := by
  have hf : MapsTo (fun t => a - t) (Icc 0 a) (Icc 0 a) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hd (t : ℝ) (_ : t ∈ Icc 0 a) :
      HasDerivWithinAt (fun s => a - s) (-1) (Icc 0 a) t :=
    ((hasDerivAt_id' t).const_sub a).hasDerivWithinAt
  refine ⟨by simpa only [sub_zero] using hz.2.1, by simpa only [sub_self] using hz.1,
    ?_, fun _ ht => hz.2.2.2.1 _ (hf ht), ?_⟩
  · simpa only [neg_one_smul] using graphSpray_affine hz.2.2.1 hf hd
  · intro t ht
    simpa only [graphMetric, inner_neg_left, inner_neg_right, neg_neg, map_neg, neg_mul_neg]
      using hz.2.2.2.2 (a - t) (hf ht)

private theorem deriv_on_closed_piece {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {V : F → F} {I : Set ℝ} (hI : IsClosed I) (he : EqOn f g I)
    (hg : IsIntegralCurveOn g (fun _ => V) I) (t : ℝ) :
    HasDerivWithinAt f (V (f t)) I t := by
  by_cases ht : t ∈ I
  · rw [he ht]
    exact (hg t ht).congr_of_mem he ht
  · rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact HasFDerivWithinAt.of_notMem_closure (by rwa [hI.closure_eq])

/-- Join consecutive rays with the same velocity at the common endpoint. -/
theorem stitch_unit_rays (ha : 0 < a) (hb : 0 < b)
    (hz : IsUnitGraphRay u K x y a z) (hw : IsUnitGraphRay u K y w b z')
    (he : (z a).2 = (z' 0).2) :
    ∃ Z, IsUnitGraphRay u K x w (a + b) Z ∧ EqOn Z z (Icc 0 a) ∧
      ∀ t ∈ Icc 0 b, Z (a + t) = z' t := by
  let Z := fun t => if t ≤ a then z t else z' (t - a)
  have hl : EqOn Z z (Icc 0 a) := fun _ ht => ite_eq_left ht.2
  have hr : EqOn Z (fun t => z' (t - a)) (Icc a (a + b)) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · simp only [Z, le_refl, ite_true, sub_self]
      exact Prod.ext (hz.2.1.trans hw.1.symm) he
    · exact ite_eq_right h.not_ge
  have hr' (t : ℝ) (ht : t ∈ Icc 0 b) : Z (a + t) = z' t := by
    simpa only [add_sub_cancel_left] using
      hr (show a + t ∈ Icc a (a + b) from ⟨le_add_of_nonneg_right ht.1, add_le_add_right ht.2 a⟩)
  have hf : MapsTo (fun t => t - a) (Icc a (a + b)) (Icc 0 b) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
  have hsol : IsIntegralCurveOn (fun t => z' (t - a)) (fun _ => graphSpray u)
      (Icc a (a + b)) := by
    intro t ht
    simpa only [Function.comp_def, one_smul] using
      (hw.2.2.1 _ (hf ht)).scomp t ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt hf
  refine ⟨Z, ⟨?_, ?_, ?_, ?_, ?_⟩, hl, hr'⟩
  · rw [hl (left_mem_Icc.mpr ha.le), hz.1]
  · rw [hr' b (right_mem_Icc.mpr hb.le), hw.2.1]
  · rw [← Icc_union_Icc_eq_Icc ha.le (le_add_of_nonneg_right hb.le)]
    intro t _
    exact (deriv_on_closed_piece isClosed_Icc hl hz.2.2.1 t).union
      (deriv_on_closed_piece isClosed_Icc hr hsol t)
  · intro t ht
    rcases Icc_subset_Icc_union_Icc (b := a) ht with h | h
    · rw [hl h]
      exact hz.2.2.2.1 t h
    · rw [hr h]
      exact hw.2.2.2.1 _ (hf h)
  · intro t ht
    rcases Icc_subset_Icc_union_Icc (b := a) ht with h | h
    · rw [hl h]
      exact hz.2.2.2.2 t h
    · rw [hr h]
      exact hw.2.2.2.2 _ (hf h)

end RemovableSingularityLean.LocalGeometry
