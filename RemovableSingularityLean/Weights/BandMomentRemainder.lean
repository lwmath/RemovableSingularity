/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDerivative
import RemovableSingularityLean.Weights.BandRadialProjection
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The volume remainders for the corrected test

§7. Use the same cutoff cost as for the signed estimate.
The radial derivative is controlled in annulus units. The loss of the
negative part of the Jacobi term is bounded by the mass, and the first
residual is kept as a separate integral.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set MeasureTheory LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

private theorem band_moment_remainder_norm {a θ f r : ℝ} {Y Z : E3}
    (ha : 0 ≤ a) (hθ : |θ| ≤ 1) (hr : 0 < r) (hz : ‖Z‖ ≤ 1) :
    ‖(2*a) • Y + (θ*f) • (r⁻¹ • Z)‖^2 ≤
      8*((f/r)^2 + (a*‖Y‖)^2) := by
  have h₀ : ‖(2*a) • Y‖ = 2*(a*‖Y‖) := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc]
  have h₁ : ‖(θ*f) • (r⁻¹ • Z)‖ ≤ |f/r| := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_mul,Real.norm_of_nonneg (by positivity),
      abs_div,abs_of_pos hr,div_eq_mul_inv]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hθ)
      (mul_le_of_le_one_right (by positivity) hz) (by positivity) (abs_nonneg _)
  have he := (norm_add_le ((2*a) • Y) ((θ*f) • (r⁻¹ • Z))).trans (add_le_add h₀.le h₁)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  have h := add_sq_le (a := 2*(a*‖Y‖)) (b := |f/r|)
  rw [sq_abs] at h
  linarith only [h,sq_nonneg (f/r)]

theorem band_moment_remainder {S : Set E3} {F : E3 → E3 → ℝ} {K C θ : ℝ}
    (hs : embedded_surface S) (hK : 0 ≤ K) (hC : 0 ≤ C) (hθ : |θ| ≤ 1)
    (χ W s r₁ : E3 → ℝ) (φ : ℝ → ℝ) (η t : ℝ) :
    let ψ := bandPsi φ η t
    let a := fun x => √(W x * ψ (s x))
    let f := fun x => χ x * a x
    let ν := fun x => gapBaseNormal S x x
    let T := fun x => joP F (x,ν x)
    let Z := fun x => ‖x‖⁻¹ • bandZ S W θ x
    let H := fun x => (2*a x) • gapBaseGradient S χ x +
      (θ*f x) • (‖x‖⁻¹ • bandR S x)
    let H₁ := fun x => if f x = 0 then 0 else T x (H x) (H x)
    let R₁ := fun x => f x^2*(C+|r₁ x|)
    let L := fun x => (f x/‖x‖)^2 + (a x*‖gapBaseGradient S χ x‖)^2
    let R := fun x => f x^2*|r₁ x|
    (∀ x ∈ S, f x ≠ 0 → 0 < ‖x‖ ∧ ‖x‖ ≤ 1 ∧ ‖T x‖ ≤ K) →
    IntegrableOn L S μ → IntegrableOn H₁ S μ → IntegrableOn R₁ S μ → IntegrableOn R S μ →
      (∀ x ∈ S, ⟪ν x,Z x⟫ = 0 ∧ ⟪ν x,H x⟫ = 0) ∧
      (∫ x in S, H₁ x ∂μ) ≤ 8*K * (∫ x in S, L x ∂μ) ∧
      (∫ x in S, R₁ x ∂μ) ≤ C * (∫ x in S, L x ∂μ) + (∫ x in S, R x ∂μ) := by
  intro ψ a f ν T Z H H₁ R₁ L R ht hL hH hR hr
  have hh (x) (hx : x ∈ S) : ⟪ν x,Z x⟫ = 0 ∧ ⟪ν x,H x⟫ = 0 := by
    have hg (g : E3 → ℝ) : ⟪ν x,gapBaseGradient S g x⟫ = 0 := by
      unfold gapBaseGradient
      rw [NormedSpace.normalize_eq_self_of_norm_eq_one (norm_gapBaseNormal hs hx)]
      exact tube_proj_tangent (norm_gapBaseNormal hs hx) _
    simp only [Z,H,bandZ,bandR,real_inner_smul_right,inner_add_right,inner_sub_right,hg,
      mul_zero,sub_zero,add_zero,and_self]
  have hl (x) : 0 ≤ L x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨hh,?_,?_⟩
  · rw [← integral_const_mul]
    refine integral_mono_ae hH (hL.const_mul _) ?_
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x hx
    by_cases hf : f x = 0
    · simp only [H₁,hf,ite_true]
      exact mul_nonneg (by positivity) (hl x)
    obtain ⟨hx',_,hT⟩ := ht x hx hf
    have hB : ‖bandR S x‖ ≤ 1 := by
      rw [band_radial_projection hs hx hx']
      exact (tube_proj_le (norm_gapBaseNormal hs hx) _).trans_eq (by
        rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx'.ne'])
    have hu : ‖H x‖^2 ≤ 8*L x :=
      band_moment_remainder_norm (sqrt_nonneg _) hθ hx' hB
    have hv := (T x (H x)).le_of_opNorm_le ((T x).le_of_opNorm_le hT (H x)) (H x)
    rw [Real.norm_eq_abs] at hv
    unfold H₁
    rw [ite_eq_right hf]
    exact ((le_abs_self _).trans hv).trans (by
      linarith only [mul_le_mul_of_nonneg_left hu hK])
  rw [← integral_const_mul,← integral_add (hL.const_mul _) hr]
  refine integral_mono_ae hR ((hL.const_mul C).add hr) ?_
  filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x hx
  have hf : f x^2 ≤ L x := by
    by_cases hz : f x = 0
    · rw [hz,zero_pow (by decide : 2 ≠ 0)]
      exact hl x
    obtain ⟨hx',hx₁,_⟩ := ht x hx hz
    unfold L
    refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa only [one_pow] using pow_le_pow_left₀ hx'.le hx₁ 2)
  change f x^2*(C+|r₁ x|) ≤ C*L x + f x^2*|r₁ x|
  rw [mul_add,mul_comm (f x^2) C]
  exact add_le_add (mul_le_mul_of_nonneg_left hf hC) le_rfl

/-- A common tolerance for the cutoff cost and the integral of the
absolute first residual. The resulting two tolerances are those in
the volume estimate. -/
theorem band_moment_remainder_sum {v Q K C C₀ C₁ : ℝ} (hv : 0 < v) (hQ : 0 ≤ Q)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (N : Finset ℕ) (H₁ R₁ L R : ℕ → ℝ) :
    let t := v/(1+C+8*K)
    0 < t ∧
    ((∀ n ∈ N, H₁ n ≤ 8*K*L n ∧ R₁ n ≤ C*L n + R n) →
      (∑ n ∈ N, L n) ≤ t*Q + C₀ → (∑ n ∈ N, R n) ≤ t*Q + C₁ →
        (∑ n ∈ N, H₁ n) ≤ v*Q + 8*K*C₀ ∧
        (∑ n ∈ N, R₁ n) ≤ v*Q + (C*C₀+C₁)) := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  refine ⟨ht,?_⟩
  intro hh hL hr
  have h₁ := Finset.sum_le_sum (s := N) (fun n hn => (hh n hn).1)
  have h₂ := Finset.sum_le_sum (s := N) (fun n hn => (hh n hn).2)
  rw [← Finset.mul_sum] at h₁
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at h₂
  have he : t*(1+C+8*K) = v := div_mul_cancel₀ _ (by positivity)
  have he' : t*(1+C+8*K)*Q = v*Q := congrArg (· * Q) he
  constructor
  · linarith only [h₁,he',mul_le_mul_of_nonneg_left hL hK,
      mul_nonneg (by positivity : 0 ≤ t*(1+C)) hQ]
  linarith only [h₂,he',mul_le_mul_of_nonneg_left hL hC,hr,mul_nonneg (mul_nonneg ht.le hK) hQ]

end RemovableSingularityLean.Weights
