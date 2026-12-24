/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngularPrimitive
public import RemovableSingularityLean.IntrinsicFlux.FluxFrameMeans
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# The two covectors in a fixed oriented frame

§5. The normal variation H takes tangent coordinates
to a variation of the vertical Hessian. In these coordinates the
circle action enters L, whereas β has no angular parameter.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ

/-- Vertical derivative of the square root of the determinant. -/
@[expose] noncomputable def fluxDRho (P : Mat) : Mat →ₗ[ℝ] ℝ where
  toFun := fluxRhoChange P
  map_add' X Y := by
    simp only [fluxRhoChange,fluxDetChange,Matrix.add_apply]
    ring
  map_smul' c X := by
    simp only [fluxRhoChange,fluxDetChange,Matrix.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

/-- Derivative of the radial coefficient at a fixed rotation. -/
@[expose] noncomputable def fluxDA (P : Mat) (t : ℝ) : Mat →ₗ[ℝ] ℝ where
  toFun := fun H => fluxAChange P H t
  map_add' X Y := by
    simp only [fluxAChange,fluxDetChange,fluxRotD,frameQuadratic,Matrix.add_apply]
    ring
  map_smul' c X := by
    simp only [fluxAChange,fluxDetChange,fluxRotD,frameQuadratic,Matrix.smul_apply,
      RingHom.id_apply,smul_eq_mul]
    ring

/-- The angular covector Dₙa − Dₙρ M₀. -/
@[expose] noncomputable def fluxL (P : Mat) (H : Vec →ₗ[ℝ] Mat) (t : ℝ) : Vec →ₗ[ℝ] ℝ :=
  (fluxDA P t).comp H - ((fluxDRho P).comp H).comp (fluxRotM P t).toLin'

/-- The covector Dₙρ JP / ρ. -/
@[expose] noncomputable def fluxBeta (P : Mat) (H : Vec →ₗ[ℝ] Mat) : Vec →ₗ[ℝ] ℝ :=
  (Real.sqrt P.det)⁻¹ • ((fluxDRho P).comp H).comp (fluxJP P).toLin'

theorem flux_L_apply (P : Mat) (H : Vec →ₗ[ℝ] Mat) (w : Vec) (t : ℝ) :
    fluxL P H t w = fluxAngularValue P (H w) (H ((fluxJP P).mulVec w)) t := by
  change fluxAChange P (H w) t - fluxDRho P (H ((fluxRotM P t).mulVec w)) = _
  simp only [fluxRotM,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,map_smul,map_sub,
    smul_eq_mul,fluxAngularValue]
  rw [div_eq_inv_mul (b := fluxRotD P t)]
  rfl

end RemovableSingularityLean.IntrinsicFlux
