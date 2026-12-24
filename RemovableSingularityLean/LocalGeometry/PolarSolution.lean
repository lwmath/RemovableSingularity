/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphTransport
import RemovableSingularityLean.LocalGeometry.GraphJacobi

/-!
# Scalar Jacobi solutions on a forward segment

§2. Reflect only the coefficients to solve on a symmetric
interval. The trajectory and its curvature need be given only on the
forward segment. The solutions have ordinary derivatives at both ends.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set

variable {T : ℝ}

/-- Solve a linear system with continuous coefficients on `[0,T]`. -/
theorem exists_linear_solution_on_segment {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (x : X) :
    ∃ f : ℝ → X, f 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivAt f (A t (f t)) t := by
  have hc : ContinuousOn (fun s => A |s|) (Icc (-T) T) :=
    hA.comp continuous_abs.continuousOn (fun s hs => ⟨abs_nonneg _, abs_le.mpr hs⟩)
  obtain ⟨f, hf, hf'⟩ := exists_linear_solution_on_Icc hT hc x
  refine ⟨f, hf, fun t ht => ?_⟩
  simpa only [abs_of_nonneg ht.1] using hf' t ⟨(neg_nonpos.mpr hT).trans ht.1, ht.2⟩

/-- Solve the scalar equation `j″ = -K j` with the polar initial conditions
for any continuous curvature along a forward segment. -/
theorem exists_scalar_polar_solution {K : ℝ → ℝ} (hT : 0 ≤ T)
    (hK : ContinuousOn K (Icc 0 T)) :
    ∃ j d : ℝ → ℝ, j 0 = 0 ∧ d 0 = 1 ∧
      (∀ t ∈ Icc 0 T, HasDerivAt j (d t) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt d (-K t * j t) t) := by
  let A := fun t => K t • ContinuousLinearMap.id ℝ ℝ
  have hA : ContinuousOn A (Icc 0 T) := hK.smul continuousOn_const
  obtain ⟨f, hf, hf'⟩ := exists_linear_solution_on_segment hT
    (continuous_graphJacobiBlock.comp_continuousOn hA) (0, 1)
  refine ⟨fun t => (f t).1, fun t => (f t).2, congrArg Prod.fst hf, congrArg Prod.snd hf,
    fun t ht => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hf' t ht),
    fun t ht => ?_⟩
  rw [neg_mul]
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hf' t ht)

end RemovableSingularityLean.LocalGeometry
