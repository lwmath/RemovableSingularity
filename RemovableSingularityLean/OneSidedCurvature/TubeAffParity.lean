/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffProduct
import RemovableSingularityLean.OneSidedCurvature.HigherSurface
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.Ring

/-!
# Reversing the chart normal in the affine equation

§4. Reflection of the fibre variable preserves the
integrand locally. The mixed derivative changes sign and the spatial
derivatives are unchanged. Reversing the shape operator together with
the normal therefore reverses both coefficients of the equation.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology LocalGeometry
open scoped RealInnerProductSpace

local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x : E3}
local notation "J" => Function.uncurry F

private theorem tube_aff_joint_flip
    (he : ∀ᶠ y in 𝓝 x, ∀ z : E3, F y (-z) = F y z) (n : E3) :
    (∀ a, D J (x,-n) (a,0) = D J (x,n) (a,0)) ∧
    ∀ a b c, D (D J) (x,-n) (a,0) (b,-c) = D (D J) (x,n) (a,0) (b,c) := by
  let R : (E3 × E3) ≃L[ℝ] E3 × E3 :=
    (ContinuousLinearEquiv.refl ℝ E3).prodCongr (ContinuousLinearEquiv.neg ℝ)
  let U := R.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have heq : J ∘ R =ᶠ[𝓝 (x,n)] J := by
    filter_upwards [continuousAt_fst.tendsto.eventually he] with p hp
    exact hp p.2
  have hd : U ∘ (D J ∘ R) =ᶠ[𝓝 (x,n)] D J := by
    filter_upwards [heq.fderiv (𝕜 := ℝ)] with p hp
    rw [R.comp_right_fderiv] at hp
    exact hp
  constructor
  · intro a
    have h := DFunLike.congr_fun hd.self_of_nhds (a,(0 : E3))
    change D J (x,-n) (a,-(0 : E3)) = D J (x,n) (a,0) at h
    rwa [neg_zero] at h
  · intro a b c
    have h := hd.fderiv_eq (𝕜 := ℝ)
    rw [U.comp_fderiv, R.comp_right_fderiv] at h
    have h' := DFunLike.congr_fun (DFunLike.congr_fun h (a,(0 : E3))) (b,c)
    change D (D J) (x,-n) (a,-(0 : E3)) (b,-c) = D (D J) (x,n) (a,0) (b,c) at h'
    rwa [neg_zero] at h'

/-- Simultaneous reversal of normal and shape negates the affine flux
and source, with the testing field and the tangent frame fixed. -/
theorem tube_aff_parity (he : ∀ᶠ y in 𝓝 x, ∀ z : E3, F y (-z) = F y z)
    (n : E3) (A : E3 →L[ℝ] E3) (f : Fin 2 → E3) (a : E3) (c : ℝ) (r : E3) :
    tubeAffZ F (x,-n) a c r = -tubeAffZ F (x,n) a c r ∧
      tubeAffG F (x,-n) (-A) f a c r = -tubeAffG F (x,n) A f a c r := by
  obtain ⟨hd,h₂⟩ := tube_aff_joint_flip he n
  have hP : joP F (x,-n) = joP F (x,n) := (higher_normal_reversal he n).1
  have hC : tubeAffC F a (x,-n) = -tubeAffC F a (x,n) := by
    apply ContinuousLinearMap.ext
    intro v
    have h := h₂ a 0 v
    rw [show ((0 : E3),-v) = -((0 : E3),v) by simp, map_neg, neg_eq_iff_eq_neg] at h
    exact h
  have hL : tubeAffLower F a (x,-n) (-A) f = -tubeAffLower F a (x,n) A f := by
    have h := h₂ a n 0
    rw [neg_zero] at h
    simp only [tubeAffLower, hd, neg_apply, inner_neg_right, Finset.sum_neg_distrib,
      show (-n,(0 : E3)) = -(n,(0 : E3)) by simp, map_neg, h]
    ring
  have hp : svProj (-n) = svProj n := by
    apply ContinuousLinearMap.ext
    intro v
    change v - ⟪-n,v⟫ • -n = v - ⟪n,v⟫ • n
    rw [inner_neg_left, neg_smul, smul_neg, neg_neg]
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    simp only [tubeAffZ, hP, hC, hp, inner_neg_right, sub_apply, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    ring
  · simp only [tubeAffG, hP, hC, hL, neg_apply, map_neg]
    ring

end RemovableSingularityLean.OneSidedCurvature
