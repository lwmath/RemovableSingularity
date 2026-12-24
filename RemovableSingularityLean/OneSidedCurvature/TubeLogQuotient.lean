/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightJet
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-!
# Tangential gradients of the quotient tests and the logarithmic weight

§4. The squared regularized length is
the denominator in the divergence tests. Its logarithmic derivative
enters the weight with half the exponent of the length.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set LocalGeometry

variable {S : Set E3} {b H s : E3 → ℝ} {x : E3}

theorem tube_log_quotient (hs : embedded_surface S) (hx : x ∈ S)
    (hb : DifferentiableAt ℝ b x) (hs' : DifferentiableAt ℝ s x) (hp : 0 < s x) :
    gapBaseGradient S (fun y => b y / s y) x =
      (s x)⁻¹ • gapBaseGradient S b x - (b x / s x ^ 2) • gapBaseGradient S s x := by
  have he : (fun y => b y / s y) = b * (fun y => s y ^ (-1 : ℝ)) := by
    funext y
    rw [Pi.mul_apply,Real.rpow_neg_one,div_eq_mul_inv]
  have hi := hs'.hasFDerivAt.rpow_const (p := -1) (Or.inl hp.ne')
  rw [he,weight_gradient_product hs hx hb hi.differentiableAt,weight_gradient_rpow hs hx hs' hp,
    Real.rpow_sub_one hp.ne',Real.rpow_neg_one,smul_smul,add_comm,sub_eq_add_neg,← neg_smul]
  congr 2
  ring

theorem tube_log_weight (hs : embedded_surface S) (hx : x ∈ S)
    (hh : DifferentiableAt ℝ H x) (hs' : DifferentiableAt ℝ s x)
    (hH : 0 < H x) (hp : 0 < s x) (β η : ℝ) :
    let m := fun y => H y ^ (-β) * s y ^ (η / 2)
    gapBaseGradient S m x = m x • ((η / (2 * s x)) • gapBaseGradient S s x -
      (β / H x) • gapBaseGradient S H x) := by
  intro m
  have h₁ := hh.hasFDerivAt.rpow_const (p := -β) (Or.inl hH.ne')
  have h₂ := hs'.hasFDerivAt.rpow_const (p := η / 2) (Or.inl hp.ne')
  have he : m = (fun y => H y ^ (-β)) * (fun y => s y ^ (η / 2)) := rfl
  rw [he,weight_gradient_product hs hx h₁.differentiableAt h₂.differentiableAt,
    weight_gradient_rpow hs hx hs' hp,weight_gradient_rpow hs hx hh hH,
    Real.rpow_sub_one hp.ne',Real.rpow_sub_one hH.ne',Pi.mul_apply,smul_sub,
    smul_smul,smul_smul,smul_smul,smul_smul,sub_eq_add_neg,← neg_smul]
  congr 2 <;> ring

end RemovableSingularityLean.OneSidedCurvature
