/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusReal
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted divergence and curl on one annulus

§7. The zeroth order term costs ordinary energy.
The square of the exchange is charged to its first power. This
keeps the coarse residual constants out of the derivative bound.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux

local notation "μ" => surfaceMeasure E3

private theorem band_moment_source_point {s d w A q u f g b J K H : ℝ} (hH : 0 ≤ H)
    (h : f ≠ 0 → 0 ≤ A ∧ s^2*A ≤ J ∧ s^2*q^2 ≤ H*(1+b^2) ∧ 0 ≤ u ∧ s^2*u ≤ K) :
    let r := d-A-q-u
    f^2 * (s^2*(d^2+w^2)) ≤
      4*(J*(f^2*A) + H*(g^2+(1+b^2)*f^2) + K*(f^2*u) + f^2*(|r|+s^2*|r|^2)) +
        f^2*(|w|+s^2*|w|^2) := by
  intro r
  by_cases hf : f = 0
  · simp only [hf,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero,add_zero,zero_add]
    positivity
  obtain ⟨ha,hA,hq,hu,hU⟩ := h hf
  have hd : d^2 ≤ 4*(A^2 + q^2 + u^2 + r^2) := by
    have he : d = A + q + (u+r) := by unfold r; ring
    rw [he]
    linarith only [sq_nonneg (A-q),sq_nonneg (u-r),sq_nonneg ((A+q)-(u+r))]
  have h₁ : s^2*d^2 ≤ 4*(J*A + H*(1+b^2) + K*u + s^2*r^2) := by
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg s),hq,
      mul_le_mul_of_nonneg_right hA ha,mul_le_mul_of_nonneg_right hU hu]
  rw [sq_abs,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg f),mul_nonneg hH (sq_nonneg g),
    mul_nonneg (sq_nonneg f) (abs_nonneg r),mul_nonneg (sq_nonneg f) (abs_nonneg w)]

theorem band_moment_source {S V : Set E3} {s d w A q u f : E3 → ℝ} {J K H : ℝ}
    (hs : embedded_surface S) (hv : MeasurableSet V) (hV : V ⊆ S)
    (hz : ∀ x ∈ S, f x ≠ 0 → x ∈ V) (hf : ContinuousOn f S)
    (hc : ContinuousOn s V) (hd : AEMeasurable d ((μ).restrict V)) (hw : Measurable w)
    (hH : 0 ≤ H) (hK : 0 ≤ K) :
    let r := fun x => d x - A x - q x - u x
    let B := fun x => f x^2*A x
    let U := fun x => f x^2*u x
    let W := fluxOrdinaryEnergy S f
    let R := fun x => f x^2*(|r x|+s x^2*|r x|^2)
    let T := fun x => f x^2*(|w x|+s x^2*|w x|^2)
    let E := fun x => f x^2*(s x^2*(d x^2+w x^2))
    (∀ x ∈ S, f x ≠ 0 → 0 ≤ A x ∧ s x^2*A x ≤ J ∧
      s x^2*q x^2 ≤ H*(1+gapBaseCurvature S x^2) ∧ 0 ≤ u x ∧ s x^2*u x ≤ K) →
    IntegrableOn B S μ → IntegrableOn W S μ → IntegrableOn U S μ →
    IntegrableOn R S μ → IntegrableOn T S μ →
    ∀ z : ℝ, (∫ x in S, U x ∂μ) ≤ z →
    IntegrableOn E S μ ∧ (∫ x in S, E x ∂μ) ≤
      4*(J*(∫ x in S, B x ∂μ) + H*(∫ x in S, W x ∂μ) + K*z + ∫ x in S, R x ∂μ) +
        ∫ x in S, T x ∂μ := by
  intro r B U W R T E h hB hW hU hR hT z hz'
  have he : AEMeasurable E ((μ).restrict V) :=
    (((hf.mono hV).pow 2).aemeasurable hv).mul (((hc.pow 2).aemeasurable hv).mul
      ((hd.pow_const (2:ℕ)).add (hw.pow_const (2:ℕ)).aemeasurable))
  have he' : AEMeasurable E ((μ).restrict S) := by
    refine ((aemeasurable_indicator_iff hv).mpr he).restrict.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x hx
    by_cases h' : x ∈ V
    · exact indicator_of_mem h' _
    have hf' : f x = 0 := not_not.mp (mt (hz x hx) h')
    rw [indicator_of_notMem h']
    simp [E,hf']
  let G := fun x => J*B x + H*W x + K*U x + R x
  have hi : IntegrableOn G S μ :=
    (((hB.const_mul J).add (hW.const_mul H)).add (hU.const_mul K)).add hR
  have hi' : IntegrableOn (fun x => 4*G x + T x) S μ := (hi.const_mul 4).add hT
  have hle : ∀ᵐ x ∂(μ).restrict S, E x ≤ 4*G x + T x := by
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x hx
    exact band_moment_source_point (w := w x) (d := d x) (g := ‖gapBaseGradient S f x‖) hH (h x hx)
  have heI : IntegrableOn E S μ := by
    refine hi'.mono' he'.aestronglyMeasurable ?_
    filter_upwards [hle] with x hx
    rwa [Real.norm_of_nonneg (show 0 ≤ E x by unfold E; positivity)]
  refine ⟨heI,(integral_mono_ae heI hi' hle).trans ?_⟩
  rw [integral_add (hi.const_mul 4) hT,integral_const_mul]
  have hi₀ : IntegrableOn (fun x => J*B x + H*W x) S μ :=
    (hB.const_mul J).add (hW.const_mul H)
  have hi₁ : IntegrableOn (fun x => J*B x + H*W x + K*U x) S μ :=
    hi₀.add (hU.const_mul K)
  unfold G
  rw [integral_add hi₁ hR,integral_add hi₀ (hU.const_mul K),
    integral_add (hB.const_mul J) (hW.const_mul H),integral_const_mul,integral_const_mul,
    integral_const_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hz' hK) _) _) (by norm_num)) _

end RemovableSingularityLean.Weights
