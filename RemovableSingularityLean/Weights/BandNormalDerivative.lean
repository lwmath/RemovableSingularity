/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVShape
public import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.LocalGeometry.TSTransitionBase
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-!
# Derivative of the normal along the local retraction

§6. Continuity fixes the sign relative to a local equation.
The differential is then, up to sign, the shape operator composed
with the tangent projection.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Topology LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

theorem band_normal_derivative {S : Set E3} {p n : E3 → E3} {x : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hpx : p x = x) (hm : ∀ᶠ z in 𝓝 x, p z ∈ S)
    (hd : HasFDerivAt p (svProj (gapBaseNormal S x x)) x) (hn : DifferentiableAt ℝ n x)
    (hsign : ∀ᶠ z in 𝓝 x, gapBaseNormal S (p z) (p z) = n z ∨
      gapBaseNormal S (p z) (p z) = -n z) :
    ‖fderiv ℝ n x‖ ≤ gapBaseCurvature S x ∧
      ∀ v, fderiv ℝ n x (svProj (gapBaseNormal S x x) v) = fderiv ℝ n x v := by
  obtain ⟨f,hf,he⟩ := exists_tangent_equation hs hm.self_of_nhds
  let N := gapLocalNormal f ∘ p
  let P := svProj (gapBaseNormal S x x)
  let L := (gapTangentialShape S (gapLocalNormal f) (p x)).comp P
  have hN : HasFDerivAt N L x :=
    (hasFDerivWithinAt_gapLocalNormal_shape hm.self_of_nhds hf).comp_hasFDerivAt x hd hm
  have hchoice : ∀ᶠ z in 𝓝 x, n z = N z ∨ n z = -N z := by
    filter_upwards [hm,hsign,hd.continuousAt.eventually (gap_local_normal_eventually hf)]
      with z hz hzn hzf
    obtain ⟨g,hg,hg'⟩ := exists_tangent_equation hs hz
    rw [hg',ts_flip_normal hz hg hzf.2.2.1] at hzn
    change n z = gapLocalNormal f (p z) ∨ n z = -gapLocalNormal f (p z)
    split at hzn
    · exact hzn.elim (fun h => Or.inr h.symm) (fun h => Or.inl (neg_injective h).symm)
    exact hzn.elim (fun h => Or.inl h.symm) (fun h => Or.inr (neg_eq_iff_eq_neg.mp h.symm))
  have hD : fderiv ℝ n x = L ∨ fderiv ℝ n x = -L := by
    by_cases h : n x = N x
    · have hne : n x ≠ -N x := by
        intro h'
        have hu : ‖N x‖ = 1 := (gap_local_normal_eventually hf).self_of_nhds.2.1
        have hv := congrArg (inner ℝ (N x)) (h.symm.trans h')
        rw [inner_neg_right,real_inner_self_eq_norm_sq,hu] at hv
        norm_num at hv
      have hh := (hn.continuousAt.ne_iff_eventually_ne hN.continuousAt.neg).mp hne
      exact Or.inl (hN.congr_of_eventuallyEq
        ((hchoice.and hh).mono fun _ hz => hz.1.resolve_right hz.2)).fderiv
    have hh := (hn.continuousAt.ne_iff_eventually_ne hN.continuousAt).mp h
    exact Or.inr (hN.neg.congr_of_eventuallyEq
      ((hchoice.and hh).mono fun _ hz => hz.1.resolve_left hz.2)).fderiv
  have hunit := norm_gapBaseNormal hs hx
  have hL : ‖L‖ ≤ gapBaseCurvature S x := by
    have hpos : 0 ≤ gapBaseCurvature S x := Real.sqrt_nonneg _
    apply ContinuousLinearMap.opNorm_le_bound _ hpos
    intro v
    refine (norm_gapTangentialShape_le S (gapLocalNormal f) (p x) (P v)).trans ?_
    rw [← he,hpx]
    exact mul_le_mul_of_nonneg_left (tube_proj_le hunit v) hpos
  have hP (v : E3) : L (P v) = L v := by
    have hp : P (P v) = P v := by
      change P v - ⟪gapBaseNormal S x x,P v⟫ • gapBaseNormal S x x = P v
      rw [tube_proj_tangent hunit v,zero_smul,sub_zero]
    exact congrArg (gapTangentialShape S (gapLocalNormal f) (p x)) hp
  rcases hD with h|h
  · rw [h]
    exact ⟨hL,hP⟩
  rw [h,norm_neg]
  exact ⟨hL,fun v => congrArg Neg.neg (hP v)⟩

end RemovableSingularityLean.Weights
