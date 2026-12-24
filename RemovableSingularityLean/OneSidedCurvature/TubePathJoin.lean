/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius

/-!
# Joining two successive path lifts

§6. Translate the time parameter of the second lift by the
duration of the first. Splitting distances at the joining time
preserves the common Lipschitz constant.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set
open scoped NNReal

theorem tube_path_join {T : Set E3} {L : ℝ≥0} {s b : ℝ} {η ν : ℝ → E3}
    {P : ℝ → E3 → Prop} (hs : 0 ≤ s) (hb : s ≤ b) (he : ν 0 = η s)
    (hη : MapsTo η (Icc 0 s) T) (hν : MapsTo ν (Icc 0 (b - s)) T)
    (hl : LipschitzOnWith L η (Icc 0 s)) (hk : LipschitzOnWith L ν (Icc 0 (b - s)))
    (hp : ∀ t ∈ Icc 0 s, P t (η t)) (hq : ∀ t ∈ Icc 0 (b - s), P (s + t) (ν t)) :
    ∃ f : ℝ → E3, f 0 = η 0 ∧ MapsTo f (Icc 0 b) T ∧ LipschitzOnWith L f (Icc 0 b) ∧
      ∀ t ∈ Icc 0 b, P t (f t) := by
  let f := fun t : ℝ => if t ≤ s then η t else ν (t - s)
  have h₁ {t : ℝ} (ht : t ≤ s) : f t = η t := ite_eq_left ht
  have h₂ {t : ℝ} (ht : s ≤ t) : f t = ν (t - s) := by
    rcases ht.eq_or_lt with rfl | h
    · rw [h₁ le_rfl,sub_self,he]
    exact ite_eq_right h.not_ge
  have hsub {t : ℝ} (ht : t ∈ Icc s b) : t - s ∈ Icc 0 (b - s) :=
    ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 s⟩
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 b) : f t ∈ T ∧ P t (f t) := by
    rcases le_total t s with h | h
    · rw [h₁ h]
      exact ⟨hη ⟨ht.1,h⟩,hp t ⟨ht.1,h⟩⟩
    rw [h₂ h]
    have H := hsub ⟨h,ht.2⟩
    exact ⟨hν H,by simpa only [add_sub_cancel] using hq _ H⟩
  have hleft {x y : ℝ} (hx : x ∈ Icc 0 s) (hy : y ∈ Icc 0 s) :
      dist (f x) (f y) ≤ L * dist x y := by
    rw [h₁ hx.2,h₁ hy.2]
    exact hl.dist_le_mul x hx y hy
  have hright {x y : ℝ} (hx : x ∈ Icc s b) (hy : y ∈ Icc s b) :
      dist (f x) (f y) ≤ L * dist x y := by
    rw [h₂ hx.1,h₂ hy.1]
    simpa only [dist_sub_right] using hk.dist_le_mul _ (hsub hx) _ (hsub hy)
  have hcross {x y : ℝ} (hx : x ∈ Icc 0 s) (hy : y ∈ Icc s b) :
      dist (f x) (f y) ≤ L * dist x y := by
    refine (dist_triangle _ (f s) _).trans ?_
    have H := add_le_add (hleft hx (right_mem_Icc.mpr hs)) (hright (left_mem_Icc.mpr hb) hy)
    rw [← mul_add,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonpos (sub_nonpos.mpr hy.1),← neg_add,sub_add_sub_cancel] at H
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hy.1))]
    exact H
  refine ⟨f,h₁ hs,fun t ht => (hpoint t ht).1,?_,fun t ht => (hpoint t ht).2⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_total x s with h | h <;> rcases le_total y s with k | k
  · exact hleft ⟨hx.1,h⟩ ⟨hy.1,k⟩
  · exact hcross ⟨hx.1,h⟩ ⟨k,hy.2⟩
  · rw [dist_comm,dist_comm x]
    exact hcross ⟨hy.1,k⟩ ⟨h,hx.2⟩
  exact hright ⟨h,hx.2⟩ ⟨k,hy.2⟩

end RemovableSingularityLean.OneSidedCurvature
