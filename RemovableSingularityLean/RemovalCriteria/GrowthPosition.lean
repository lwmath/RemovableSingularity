/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.RemovalCriteria.MovingField

/-!
# First variation of the weighted position field

§3. Homogeneity reduces the contraction with the identity
to twice the integrand. The derivative of the scalar weight pairs
with the anisotropic position field.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open InnerProductSpace
open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem growth_position {F : E3 → E3 → ℝ} {x n : E3} {φ : E3 → ℝ}
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hd : DifferentiableAt ℝ (F x) n) (hφ : DifferentiableAt ℝ φ x) :
    firstVariationDensity F (φ • (id : E3 → E3)) x n =
      φ x * (2 * F x n + fderiv ℝ (fun y => F y n) x x) +
        fderiv ℝ φ x (F x n • x - ⟪n,x⟫ • gradient (F x) n) := by
  let L := fderiv ℝ φ x
  have htrace : ∑ i, ⟪b₃ i,L.smulRight x (b₃ i)⟫ = L x := by
    conv_rhs => rw [← (b₃).sum_repr' x,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smulRight_apply,real_inner_smul_right,map_smul,smul_eq_mul,mul_comm]
  rw [firstVariationDensity_smul hφ differentiableAt_id,firstVariationDensity_eq_contraction,
    fderiv_id,anisotropicContraction_id hh hd,id_eq,add_comm _ (2 * F x n),
    anisotropicContraction,htrace,ContinuousLinearMap.smulRight_apply,real_inner_smul_right,
    map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm _ ⟪n,x⟫]

end RemovableSingularityLean.RemovalCriteria
