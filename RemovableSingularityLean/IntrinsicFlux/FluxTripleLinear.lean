/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases

/-!
# Independence of the two differences at a triple tie

§5. Three distinct points of the unit sphere are affinely
independent. Their differences thus span the entire tangent plane.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric EuclideanGeometry
open scoped RealInnerProductSpace

theorem flux_triple_linear {n a b c w : E3} (hn : ‖n‖ = 1) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hna : ⟪n, a⟫ = 0) (hnb : ⟪n, b⟫ = 0)
    (hnc : ⟪n, c⟫ = 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnw : ⟪n, w⟫ = 0) (hw₁ : ⟪a - b, w⟫ = 0) (hw₂ : ⟪a - c, w⟫ = 0) :
    w = 0 := by
  let v : Fin 3 → E3 := ![a, b, c]
  have hs : Cospherical (sphere (0 : E3) 1) := ⟨0, 1, fun _ h => h⟩
  have hi : AffineIndependent ℝ v := hs.affineIndependent_of_mem_of_ne
    (mem_sphere_zero_iff_norm.mpr ha) (mem_sphere_zero_iff_norm.mpr hb)
    (mem_sphere_zero_iff_norm.mpr hc) hab hac hbc
  have hspan : vectorSpan ℝ (range v) ≤ (ℝ ∙ n)ᗮ ⊓ (ℝ ∙ w)ᗮ := by
    rw [vectorSpan_range_eq_span_range_vsub_left ℝ v 0]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_⟩
    · fin_cases j <;> simp [v, inner_sub_right, hna, hnb, hnc]
    · fin_cases j <;> simp [v, hw₁, hw₂]
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hr : Module.finrank ℝ (ℝ ∙ n)ᗮ = 2 :=
    Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have he : vectorSpan ℝ (range v) = (ℝ ∙ n)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq (hspan.trans inf_le_left)
      ((hi.finrank_vectorSpan (by simp : Fintype.card (Fin 3) = 2 + 1)).trans hr.symm)
  rw [he] at hspan
  have hw := (hspan (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hnw)).2
  exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw)

end RemovableSingularityLean.IntrinsicFlux
