/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarDirection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lifting nearby unit velocities to small angles

§2. In an orthonormal frame centered at a given velocity, the
second component determines the angle on the open half-circle with
positive first component. Small changes of velocity give small angles.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem expand_orthonormal_pair {a b : E} (hd : Module.finrank ℝ E = 2)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (v : E) :
    ⟪a, v⟫ • a + ⟪b, v⟫ • b = v := by
  let L : E →L[ℝ] ℝ × ℝ := (innerSL ℝ a).prod (innerSL ℝ b)
  have hL (s t : ℝ) : L (s • a + t • b) = (s, t) := by
    have hba := (real_inner_comm a b).trans hab
    change (⟪a, s • a + t • b⟫, ⟪b, s • a + t • b⟫) = _
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ha, hb, hab, hba, one_pow, mul_one, mul_zero, add_zero, zero_add]
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ) := by
    rw [hd, Module.finrank_prod, Module.finrank_self]
  have hsurj : Function.Surjective L.toLinearMap := fun p => ⟨_, hL p.1 p.2⟩
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact hinj (hL _ _)

/-- Unit vectors near the first frame vector have angles in any prescribed
neighborhood of zero. -/
theorem eventually_rayInitial {u : E → ℝ} {x a b : E}
    (hd : Module.finrank ℝ E = 2) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    {V : Set ℝ} (hv : V ∈ 𝓝 0) :
    ∀ᶠ v in 𝓝 (rayInitial u x a b 0).2, graphMetric (fderiv ℝ u x) v v = 1 →
      ∃ θ ∈ V, (x, v) = rayInitial u x a b θ := by
  let p := fderiv ℝ u x
  let Q := graphFrameInv p (graphBasis p)
  let v₀ := (rayInitial u x a b 0).2
  have h0 : Q v₀ = a := by
    simp only [v₀, rayInitial, rayDirection, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, add_zero, Q, p, graphFrameInv_left (graphMetric_graphBasis _)]
  have hpos : ∀ᶠ v in 𝓝 v₀, 0 < ⟪a, Q v⟫ :=
    continuousAt_const.eventually_lt ((innerSL ℝ a).continuous.comp Q.continuous).continuousAt
      (by
        change 0 < ⟪a, Q v₀⟫
        rw [h0, real_inner_self_eq_norm_sq, ha, one_pow]
        exact zero_lt_one)
  have hmem : ∀ᶠ v in 𝓝 v₀, Real.arcsin ⟪b, Q v⟫ ∈ V := by
    have hc : Continuous (fun v => Real.arcsin ⟪b, Q v⟫) :=
      Real.continuous_arcsin.comp ((innerSL ℝ b).continuous.comp Q.continuous)
    apply hc.continuousAt.preimage_mem_nhds
    rwa [h0, real_inner_comm, hab, Real.arcsin_zero]
  filter_upwards [hpos, hmem] with v hcos hθ
  intro hvv
  have hQ : graphBasis p (Q v) = v := graphFrameInv_right (graphMetric_graphBasis p) v
  have hex := expand_orthonormal_pair hd ha hb hab (Q v)
  have he : ⟪a, Q v⟫ ^ 2 + ⟪b, Q v⟫ ^ 2 = 1 := by
    have h := graphMetric_graphBasis p (Q v) (Q v)
    rw [hQ, show graphMetric p v v = 1 from hvv] at h
    nth_rw 1 [← hex] at h
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ← sq, ← sq] at h
    exact h.symm
  have hsin : ⟪b, Q v⟫ ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one _).mp ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq he))
  refine ⟨_, hθ, Prod.ext rfl ?_⟩
  change v = graphBasis p (rayDirection a b (Real.arcsin ⟪b, Q v⟫))
  rw [rayDirection, Real.sin_arcsin' hsin, Real.cos_arcsin, ← eq_sub_of_add_eq he,
    Real.sqrt_sq hcos.le, hex, hQ]

end RemovableSingularityLean.LocalGeometry
