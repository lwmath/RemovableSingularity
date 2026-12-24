/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Comparing two limiting planes

§3. Two great circles have a common point. To compare their planes
one can use two surface points where the prescribed normals have small
tangential projections. If these points coincide or share an approximate
normal at arbitrarily small errors, the two planes agree.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open FiniteGenus NormedSpace Submodule
open scoped RealInnerProductSpace

/-- A common point of the two great circles, including the coincident case. -/
theorem white_common_perpendicular (n m : E3) :
    ∃ w : E3, ‖w‖ = 1 ∧ ⟪w, n⟫ = 0 ∧ ⟪w, m⟫ = 0 := by
  let P := span ℝ ({n, m} : Set E3)
  have hP : Module.finrank ℝ P ≤ 2 := by
    refine (finrank_span_le_ncard _ ((Set.finite_singleton m).insert n)).trans ?_
    simpa only [Set.ncard_singleton] using Set.ncard_insert_le n {m}
  have hdim := P.finrank_add_finrank_orthogonal
  rw [show Module.finrank ℝ E3 = 3 from finrank_euclideanSpace_fin] at hdim
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ Pᗮ by omega)
  have hw' : NormedSpace.normalize (w : E3) ∈ Pᗮ := Pᗮ.smul_mem _ w.property
  refine ⟨_, norm_normalize (show (w : E3) ≠ 0 from fun e => hw (Subtype.ext e)),
    inner_left_of_mem_orthogonal ?_ hw', inner_left_of_mem_orthogonal ?_ hw'⟩
  · exact subset_span (Set.mem_insert n {m})
  · exact subset_span (Set.mem_insert_of_mem n (Set.mem_singleton m))

variable {S : Set E3} {x n m u : E3} {a b : ℝ}

private theorem near_normal (hs : embedded_surface S)
    {φ : EuclideanSpace ℝ (Fin 2) → E3} (h : normal_chart S x u φ)
    (hn : ‖n‖ = 1) (ha : ‖surfaceProjection hs x n‖ ≤ a) :
    dist n u ≤ 2 * a ∨ dist n (-u) ≤ 2 * a := by
  rw [h.project hs] at ha
  have ht := (abs_norm_sub_norm_le n (⟪n, u⟫ • u)).trans ha
  rw [hn, norm_smul, Real.norm_eq_abs, h.1, mul_one] at ht
  have hd (t : ℝ) (ht' : |⟪n, u⟫ - t| ≤ a) : dist n (t • u) ≤ 2 * a := by
    rw [two_mul, dist_eq_norm]
    apply (norm_sub_le_norm_sub_add_norm_sub n (⟪n, u⟫ • u) (t • u)).trans
    refine add_le_add ha ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, h.1, mul_one]
    exact ht'
  rcases le_total 0 ⟪n, u⟫ with hpos | hneg
  · rw [abs_of_nonneg hpos, abs_sub_comm] at ht
    exact Or.inl (by simpa only [one_smul] using hd 1 ht)
  · rw [abs_of_nonpos hneg, sub_neg_eq_add, add_comm, ← sub_neg_eq_add] at ht
    exact Or.inr (by simpa only [neg_one_smul] using hd (-1) ht)

private theorem compare_through_normal
    (hn : dist n u ≤ a ∨ dist n (-u) ≤ a) (hm : dist m u ≤ b ∨ dist m (-u) ≤ b) :
    dist n m ≤ a + b ∨ dist n (-m) ≤ a + b := by
  rcases hn with hn | hn <;> rcases hm with hm | hm
  · exact Or.inl ((dist_triangle_right n m u).trans (add_le_add hn hm))
  · apply Or.inr
    apply (dist_triangle_right n (-m) u).trans
    exact add_le_add hn (by simpa only [dist_neg_neg, neg_neg] using
      (dist_neg_neg m (-u)).le.trans hm)
  · apply Or.inr
    apply (dist_triangle_right n (-m) (-u)).trans
    exact add_le_add hn ((dist_neg_neg m u).le.trans hm)
  · exact Or.inl ((dist_triangle_right n m (-u)).trans (add_le_add hn hm))

private theorem compare_at_point (hs : embedded_surface S) (hx : x ∈ S)
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1)
    (ha : ‖surfaceProjection hs x n‖ ≤ a) (hb : ‖surfaceProjection hs x u‖ ≤ b) :
    dist n u ≤ 2 * a + 2 * b ∨ dist n (-u) ≤ 2 * a + 2 * b := by
  obtain ⟨_, _, h⟩ := exists_normal_chart hs hx
  exact compare_through_normal (near_normal hs h hn ha) (near_normal hs h hu hb)

/-- Coincidence or a common approximate normal at every accuracy rules
out distinct limiting planes. Neither surface normals nor the intermediate
direction need a consistent orientation. -/
theorem white_two_planes (hs : embedded_surface S) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      ∃ x ∈ S, ∃ y ∈ S,
        ‖surfaceProjection hs x n‖ ≤ ε ∧ ‖surfaceProjection hs y m‖ ≤ ε ∧
        (x = y ∨ ∃ u : E3, ‖u‖ = 1 ∧ ‖surfaceProjection hs x u‖ ≤ 5 * ε ∧
          ‖surfaceProjection hs y u‖ ≤ 5 * ε)) :
    m = n ∨ m = -n := by
  by_contra hne
  have hδ := lt_min (dist_pos.mpr (not_or.mp hne).1) (dist_pos.mpr (not_or.mp hne).2)
  obtain ⟨ε, hε, hsmall⟩ := exists_between
    (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (div_pos hδ (by norm_num : (0 : ℝ) < 24)))
  obtain ⟨hε', hdist⟩ := lt_min_iff.mp hsmall
  obtain ⟨x, hx, y, hy, hx', hy', hxy⟩ := h ε hε hε'
  obtain ⟨u, hu, hxu, hyu⟩ : ∃ u : E3, ‖u‖ = 1 ∧
      ‖surfaceProjection hs x u‖ ≤ 5 * ε ∧ ‖surfaceProjection hs y u‖ ≤ 5 * ε := by
    rcases hxy with rfl | hxy
    · have hnx : ‖surfaceProjection hs x n‖ ≤ 5 * ε := hx'.trans (by linarith only [hε])
      exact ⟨n, hn, hnx, hnx⟩
    · exact hxy
  have hnear := compare_through_normal (compare_at_point hs hy hm hu hy' hyu)
    (compare_at_point hs hx hn hu hx' hxu)
  have hfar := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 24)).mp hdist
  exact hfar.not_ge ((min_le_iff.mpr hnear).trans (by linarith))

end RemovableSingularityLean.RemovalCriteria
