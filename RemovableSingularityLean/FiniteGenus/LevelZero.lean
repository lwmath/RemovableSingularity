/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.Levels
public import RemovableSingularityLean.Foundations.Integrand
import RemovableSingularityLean.FiniteGenus.DirectionInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A tangent direction on the zero leaf

§3. Test the implicit height differential on the projection
of the point onto the tangent plane of the direction sphere. The disk
label may depend on the radial variable in the ambient parameter space.
Only its tangential derivative enters the estimate.
-/

public section

open Set Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {x d : E3} {S U : Set E3} {W : (E3 × E3) × ℝ → ℝ} {u : E3 × E3 → ℝ}

private theorem tangent_test (hd : ‖d‖ = 1) {a : ℝ} (ha : a ∈ Ioc 0 (5 / 4))
    {A B : E3 →L[ℝ] ℝ} (hz : |⟪d, x⟫| ≤ 1 / 8 * ‖x‖) (hB : ‖B‖ ≤ 1 / 8 * ‖x‖)
    (hA : ∀ v, ⟪d, v⟫ = 0 → B v + a * A v = ⟪v, x⟫) :
    ∃ w : E3, ⟪d, w⟫ = 0 ∧ ‖w‖ ≤ 1 ∧ ‖x‖ / 2 ≤ ‖A w‖ := by
  by_cases hx : x = 0
  · exact ⟨0, inner_zero_right _, by simp, by simp [hx]⟩
  have hp := norm_pos_iff.mpr hx
  let v := x - ⟪d, x⟫ • d
  have ht : ⟪d, v⟫ = 0 := by
    unfold v
    rw [inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hd, one_pow, mul_one, sub_self]
  have hv : ‖v‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ hp.le
    unfold v
    rw [norm_sub_sq_real, norm_smul, hd, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm d x]
    linarith only [sq_nonneg ⟪d, x⟫]
  have h₁ := hA v ht
  have hinner : ⟪v, x⟫ = ‖x‖ ^ 2 - ⟪d, x⟫ ^ 2 := by
    unfold v
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← sq]
  rw [hinner] at h₁
  have h₂ : B v ≤ 1 / 8 * ‖x‖ * ‖x‖ :=
    (le_abs_self _).trans ((B.le_opNorm v).trans (mul_le_mul hB hv (norm_nonneg _)
      (mul_nonneg (by norm_num) hp.le)))
  have h₃ : a * A v ≤ 5 / 4 * ‖A v‖ :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) ha.1.le).trans
      (mul_le_mul_of_nonneg_right ha.2 (abs_nonneg _))
  have hs := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hs
  refine ⟨‖x‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [real_inner_smul_right, ht, mul_zero]
  · rw [norm_smul_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_le_iff₀ hp, mul_one]
    exact hv
  · rw [map_smul, norm_smul_of_nonneg (inv_nonneg.mpr hp.le), le_inv_mul_iff₀ hp]
    linarith only [h₁, h₂, h₃, hs, sq_nonneg ‖x‖]

private theorem tangent_label_derivative (hd : ‖d‖ = 1)
    (hW : DifferentiableAt ℝ W ((x, d), 0)) (hu : DifferentiableAt ℝ u (x, d))
    (hz : u (x, d) = 0)
    (heq : ∀ᶠ p in 𝓝 (x, d), W (p, u p) = ⟪normalize p.2, p.1⟫)
    (v : E3) (hv : ⟪d, v⟫ = 0) :
    fderiv ℝ (fun b => W ((x, b), 0)) d v +
      fderiv ℝ W ((x, d), 0) (0, 1) * fderiv ℝ (fun b => u (x, b)) d v = ⟪v, x⟫ := by
  have hn := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  have he : DifferentiableAt ℝ (normalize : E3 → E3) d :=
    (((contDiffAt_norm ℝ (n := 1) hn).inv (norm_ne_zero_iff.mpr hn)).smul
      contDiffAt_id).differentiableAt one_ne_zero
  have ht : fderiv ℝ (normalize : E3 → E3) d v = v := by
    have hr : radialDirection (normalize : E3 → E3) = id := by
      funext y
      rw [radialDirection, normalize_normalize, norm_smul_normalize]
      rfl
    rw [← radialDirection_tangent he hd hv, hr, fderiv_id]
    rfl
  let A := fderiv ℝ (fun b => u (x, b)) d
  let F := fderiv ℝ W ((x, d), 0)
  have hi := (hasFDerivAt_const (𝕜 := ℝ) x d).prodMk (hasFDerivAt_id d)
  have ha : HasFDerivAt (fun b => u (x, b)) A d :=
    (hu.hasFDerivAt.comp d hi).differentiableAt.hasFDerivAt
  have hF : HasFDerivAt W F ((x, d), u (x, d)) := by
    rw [hz]
    exact hW.hasFDerivAt
  have hl := hF.comp d (hi.prodMk ha)
  have hr := he.hasFDerivAt.inner ℝ (hasFDerivAt_const x d)
  have hj := DFunLike.congr_fun
    (hl.unique (hr.congr_of_eventuallyEq (hi.continuousAt.eventually heq))) v
  have heval : F ((0, v), A v) = ⟪v, x⟫ := by
    simpa [fderivInnerCLM_apply, ht] using hj
  have hB := hW.hasFDerivAt.comp d (hi.prodMk (hasFDerivAt_const (0 : ℝ) d))
  erw [hB.fderiv]
  change F ((0, v), 0) + F (0, 1) * A v = _
  rw [show ((0, v), A v) = ((0, v), 0) + A v • ((0, 1) : (E3 × E3) × ℝ) by simp,
    map_add, map_smul, smul_eq_mul, mul_comm] at heval
  exact heval

/-- At height zero the direction covector tested on a tangent vector
of length at most one has magnitude at least half the radius. -/
theorem zero_leaf_direction (hd : ‖d‖ = 1)
    (hS : Convex ℝ S) (h0 : (0 : E3) ∈ S) (hx : x ∈ S)
    (hU : Convex ℝ U) (hθ : U ∈ 𝓝 d)
    (hv : ∀ b ∈ U, W ((0, b), 0) = 0)
    (hc : ∀ y ∈ S, ∀ b ∈ U, DifferentiableAt ℝ (fun r => W ((r, b), 0)) y ∧
      ‖fderiv ℝ (fun r => W ((r, b), 0)) y‖ ≤ 1 / 8)
    (hm : ∀ y ∈ S, ∀ b ∈ U, DifferentiableAt ℝ (fun a =>
      fderiv ℝ (fun r => W ((r, a), 0)) y) b ∧
        ‖fderiv ℝ (fun a => fderiv ℝ (fun r => W ((r, a), 0)) y) b‖ ≤ 1 / 8)
    (hW : DifferentiableAt ℝ W ((x, d), 0))
    (hp : fderiv ℝ W ((x, d), 0) (0, 1) ∈ Ioc 0 (5 / 4))
    (hu : DifferentiableAt ℝ u (x, d)) (hz : u (x, d) = 0)
    (heq : ∀ᶠ p in 𝓝 (x, d), W (p, u p) = ⟪normalize p.2, p.1⟫) :
    ∃ w : E3, ⟪d, w⟫ = 0 ∧ ‖w‖ ≤ 1 ∧ ‖x‖ / 2 ≤ ‖fderiv ℝ (fun b => u (x, b)) d w‖ := by
  have ht := mem_of_mem_nhds hθ
  have hb := parameter_derivative_le (v := fun y b => W ((y, b), 0))
    (η := 1 / 8) (by norm_num) hS h0 hx hU hθ hv (fun y hy b h => (hc y hy b h).1) hm
  have hj : |⟪d, x⟫| ≤ 1 / 8 * ‖x‖ := by
    have hg := hS.norm_image_sub_le_of_norm_fderiv_le (f := fun y => W ((y, d), 0))
      (fun y h => (hc y h d ht).1) (fun y h => (hc y h d ht).2) h0 hx
    have hr : W ((x, d), u (x, d)) = ⟪normalize d, x⟫ := heq.self_of_nhds
    rw [hz, normalize_eq_self_of_norm_eq_one hd] at hr
    rwa [hr, hv d ht, sub_zero, sub_zero, Real.norm_eq_abs] at hg
  exact tangent_test hd hp hj hb (tangent_label_derivative hd hW hu hz heq)

end RemovableSingularityLean.FiniteGenus