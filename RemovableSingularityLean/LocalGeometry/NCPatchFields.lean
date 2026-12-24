/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Flow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Linarith

/-!
# Replacing one velocity by another in a smaller window

§2. The interpolated field equals the second field near
the top of the cutoff and the first field below the transition.
Both differences are pointwise scalar multiples of the original
difference, so they preserve the tangency condition.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Bundle Real
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]

/-- Local replacements for comparing two fields with equal normal components. -/
theorem nc_patch_fields {X Y : (x : N) → TangentSpace I₃ x} {U W : Set N} {ψ : N → ℝ}
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hY : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Y x)))
    (hXW : closure {x | X x ≠ 0} ⊆ W) (hYW : closure {x | Y x ≠ 0} ⊆ W)
    (hψ : ContMDiff I₃ 𝓘(ℝ, ℝ) 1 ψ) (hψU : tsupport ψ ⊆ U) :
    ∃ Z P Q : (x : N) → TangentSpace I₃ x,
      ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Z x)) ∧
      ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (P x)) ∧
      ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Q x)) ∧
      closure {x | Z x ≠ 0} ⊆ W ∧ closure {x | P x ≠ 0} ⊆ U ∧ closure {x | Q x ≠ 0} ⊆ U ∧
      (∀ x, 1 / 8 ≤ ψ x → P x = X x ∧ Q x = Z x) ∧
      (∀ x, ψ x ≤ 7 / 8 → Z x = X x ∧ Q x = P x) ∧
      (∀ x, 15 / 16 ≤ ψ x → Z x = Y x) ∧ (∀ x, X x = Y x → Z x = Y x) ∧
      (∀ x, ∃ a b : ℝ, Q x - P x = a • (Y x - X x) ∧ Y x - Z x = b • (Y x - X x)) := by
  let χ : N → ℝ := fun x => smoothTransition (8 * ψ x)
  let η : N → ℝ := fun x => smoothTransition (16 * (ψ x - 7 / 8))
  have hχ : ContMDiff I₃ 𝓘(ℝ, ℝ) 1 χ := by
    have hc : ContDiff ℝ 1 (fun s : ℝ => smoothTransition (8 * s)) :=
      (smoothTransition.contDiff (n := 1)).comp (contDiff_const.mul contDiff_id)
    exact hc.contMDiff.comp hψ
  have hη : ContMDiff I₃ 𝓘(ℝ, ℝ) 1 η := by
    have hc : ContDiff ℝ 1 (fun s : ℝ => smoothTransition (16 * (s - 7 / 8))) :=
      (smoothTransition.contDiff (n := 1)).comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact hc.contMDiff.comp hψ
  let Z : (x : N) → TangentSpace I₃ x := fun x => X x + η x • (Y x - X x)
  let P : (x : N) → TangentSpace I₃ x := fun x => χ x • X x
  let Q : (x : N) → TangentSpace I₃ x := fun x => χ x • Z x
  have hZ : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Z x)) :=
    hX.add_section (hη.smul_section (hY.sub_section hX))
  have hloc (V : (x : N) → TangentSpace I₃ x) : closure {x | χ x • V x ≠ 0} ⊆ U := by
    refine (closure_mono ?_).trans hψU
    intro x hx hzero
    have hχ0 : χ x = 0 := smoothTransition.zero_of_nonpos (by rw [hzero, mul_zero])
    exact hx (by rw [hχ0, zero_smul])
  refine ⟨Z,P,Q,hZ,hχ.smul_section hX,hχ.smul_section hZ,?_,hloc X,hloc Z,?_,?_,?_,?_,?_⟩
  · have hs : {x | Z x ≠ 0} ⊆ {x | X x ≠ 0} ∪ {x | Y x ≠ 0} := by
      intro x hx
      by_cases h : X x = 0
      · exact Or.inr fun hy => hx (by simp only [Z,h,hy,sub_self,smul_zero,add_zero])
      · exact Or.inl h
    exact (closure_mono hs).trans (by rw [closure_union]; exact union_subset hXW hYW)
  · intro x hx
    have hχ1 : χ x = 1 := smoothTransition.one_of_one_le (by linarith)
    simp only [P,Q,hχ1,one_smul,and_self]
  · intro x hx
    have hη0 : η x = 0 := smoothTransition.zero_of_nonpos (by linarith)
    simp only [P,Q,Z,hη0,zero_smul,add_zero,and_self]
  · intro x hx
    have hη1 : η x = 1 := smoothTransition.one_of_one_le (by linarith)
    simp only [Z,hη1,one_smul,add_sub_cancel]
  · intro x hx
    simp only [Z,hx,sub_self,smul_zero,add_zero]
  · intro x
    refine ⟨χ x * η x,1 - η x,?_,?_⟩
    · simp only [P,Q,Z,← smul_sub,add_sub_cancel_left,mul_smul]
    · simp only [Z,sub_add_eq_sub_sub,sub_smul,one_smul]

end RemovableSingularityLean.LocalGeometry
