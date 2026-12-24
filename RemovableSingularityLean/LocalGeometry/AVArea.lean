/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Transport of an area vector

§2. The adjoint of the inverse transports a conormal, and the
ambient Jacobian turns it into the area vector. The absolute determinant
allows independent choices of orientation on the two tangent spaces.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped InnerProductSpace RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {L : E →L[ℝ] F} {n : E}

/-- The area vector of the image plane under an invertible linear map. -/
@[expose] noncomputable def avArea (L : E →L[ℝ] F) (n : E) : F :=
  L.toLinearMap.normDet • L.inverse.adjoint n

theorem avArea_id (n : E) : avArea (ContinuousLinearMap.id ℝ E) n = n := by
  rw [avArea, ContinuousLinearMap.inverse_id, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]
  change (LinearMap.id : E →ₗ[ℝ] E).normDet • n = _
  rw [LinearMap.normDet_id, one_smul]

theorem avArea_neg (L : E →L[ℝ] F) (n : E) : avArea L (-n) = -avArea L n := by
  rw [avArea, avArea, map_neg, smul_neg]

theorem avArea_pair (hL : Function.Bijective L) (n v : E) :
    ⟪avArea L n, L v⟫ = L.toLinearMap.normDet * ⟪n, v⟫ := by
  have hi : L.IsInvertible :=
    ⟨(LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv, rfl⟩
  rw [avArea, real_inner_smul_left, L.inverse.adjoint_inner_left, hi.inverse_apply_self]

theorem avArea_orthogonal (hL : Function.Bijective L) {v : E} (hv : ⟪n, v⟫ = 0) :
    ⟪avArea L n, L v⟫ = 0 := by
  rw [avArea_pair hL, hv, mul_zero]

theorem avArea_ne_zero (hL : Function.Bijective L) (hn : ‖n‖ = 1) : avArea L n ≠ 0 := by
  intro h
  have he := avArea_pair hL n n
  rw [h, inner_zero_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at he
  exact LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp he.symm (LinearMap.ker_eq_bot.mpr hL.1)

end RemovableSingularityLean.LocalGeometry
