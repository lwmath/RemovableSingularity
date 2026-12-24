/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.OrderedLine.EdgeCancellation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Transport of the physical edge pairing into the fixed metric

§6. Send the second field through the same map B
as in the interior estimate. On the first field use the adjoint of
the inverse, composed with the actual tensor or skew map at the
center. This preserves the mixed pairing exactly for every entry.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Real
open scoped RealInnerProductSpace

theorem band_line_dual {B : E3 →L[ℝ] E3} {l : ℝ} (hl : 0 < l)
    (hb : ∀ v, l*‖v‖^2 ≤ ‖B v‖^2) :
    ∃ R : (E3 →L[ℝ] E3) → E3 →L[ℝ] E3,
      (∀ Q, ‖R Q‖ ≤ (√l)⁻¹ * ‖Q‖) ∧
      ∀ (s : Finset ℝ) (m k : ℝ → ℝ) (θ T : ℝ) (Q : ℝ → E3 →L[ℝ] E3)
        (Y : ℝ → ℝ → E3) (Z : ℝ → E3) (x : ℝ),
        edgeAverage s m k θ T (fun _ z y => R (Q z) (Y z y)) (B ∘ Z) x =
          edgeAverage s m k θ T (fun _ z y => Q z (Y z y)) Z x := by
  have hl' : 0 < √l := sqrt_pos.mpr hl
  have h (v) : √l * ‖v‖ ≤ ‖B v‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _),mul_pow,sq_sqrt hl.le]
    exact hb v
  have hi : Function.Injective B := by
    intro v w hv
    have H := h (v-w)
    rw [map_sub,hv,sub_self,norm_zero] at H
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right H hl'))
  let A := (LinearEquiv.ofBijective B.toLinearMap
    ⟨hi,(LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hi⟩).toContinuousLinearEquiv
  let D := A.symm.toContinuousLinearMap
  have hd (v) : D (B v) = v := A.symm_apply_apply v
  have hD : ‖D‖ ≤ (√l)⁻¹ := by
    refine D.opNorm_le_bound (by positivity) fun v => ?_
    have he : B (D v) = v := A.apply_symm_apply v
    rw [le_inv_mul_iff₀ hl']
    exact (h (D v)).trans_eq (congrArg norm he)
  let R := fun Q : E3 →L[ℝ] E3 => D.adjoint.comp Q
  refine ⟨R,?_,?_⟩
  · intro Q
    refine (D.adjoint.opNorm_comp_le Q).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  intro s m k θ T Q Y Z x
  have hmean (u : Bias) (y q : ℝ) :
      entryMean s m (B ∘ Z) x y u q = B (entryMean s m Z x y u q) := by
    simp only [entryMean,Function.comp_apply,map_smul,map_add,map_sum]
  have he (y : ℝ) (v : E3) : ⟪R (Q x) (Y x y),B v⟫ = ⟪Q x (Y x y),v⟫ := by
    unfold R
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,hd]
  simp only [edgeAverage,hmean,Function.comp_apply,← map_sub,he]

end RemovableSingularityLean.Weights
