/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import RemovableSingularityLean.LocalGeometry.LogGapGeometry
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Regularity of normal coordinates

§2 of `gaplemma`. The bound on height times curvature keeps
the tangential differential injective. The unit normal supplies the
remaining direction for the local extension of height variations.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped RealInnerProductSpace

/-- At height `z`, the tangential derivative of the normal coordinates is
`i ∘ (I + z A) ∘ e`, with `A` representing the derivative of the normal. -/
theorem exists_gap_coordinate_deriv
    {E T W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {X n : E → W} {x : E} {z : ℝ} {e : E ≃L[ℝ] T} {i : T →ₗᵢ[ℝ] W} {A : T →L[ℝ] T}
    (hd : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ W)
    (hn : ‖n x‖ = 1) (hi : ∀ v, ⟪n x, i v⟫ = 0)
    (hX : HasFDerivAt X (i.toContinuousLinearMap.comp e.toContinuousLinearMap) x)
    (hdn : HasFDerivAt n (i.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)) x)
    (hz : 0 ≤ z) (hsmall : z * ‖A‖ ≤ 1 / 2) :
    ∃ D : (E × ℝ) ≃L[ℝ] W,
      HasFDerivAt (fun p : E × ℝ => X p.1 + p.2 • n p.1) (D : (E × ℝ) →L[ℝ] W) (x, z) := by
  let P := ContinuousLinearMap.fst ℝ E ℝ
  let Q := ContinuousLinearMap.snd ℝ E ℝ
  let B := i.toContinuousLinearMap
  let F := (B.comp e.toContinuousLinearMap).comp P +
    (z • (B.comp (A.comp e.toContinuousLinearMap)).comp P + Q.smulRight (n x))
  have hF : HasFDerivAt (fun p : E × ℝ => X p.1 + p.2 • n p.1) F (x, z) :=
    (hX.comp (x, z) hasFDerivAt_fst).fun_add
      (hasFDerivAt_snd.fun_smul (hdn.comp (x, z) hasFDerivAt_fst))
  have hinj : Function.Injective F.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, t⟩ hzero
    change i (e v) + (z • i (A (e v)) + t • n x) = 0 at hzero
    have ht := congrArg (fun y => ⟪n x, y⟫) hzero
    simp only [inner_add_right, real_inner_smul_right, hi, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one, mul_zero, zero_add, inner_zero_right] at ht
    rw [ht, zero_smul, add_zero, ← map_smul, ← map_add] at hzero
    have hb := (gap_cofactor_bounds (D := A) le_rfl hz hsmall (e v)).1
    rw [← i.norm_map (e v + z • A (e v)), hzero, norm_zero, div_le_iff₀ zero_lt_two,
      zero_mul] at hb
    have hv : e v = 0 := norm_le_zero_iff.mp hb
    exact Prod.ext (e.injective (hv.trans (map_zero e).symm)) ht
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj
  exact ⟨(LinearEquiv.ofBijective F.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, hF⟩

end RemovableSingularityLean.LocalGeometry
