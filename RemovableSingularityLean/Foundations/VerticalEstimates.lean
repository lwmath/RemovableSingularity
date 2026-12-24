/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Positivity

/-!
# Vertical regularity and Hessian bounds

§1. Restrict the bundle integrand to a fixed tangent space,
then read the vertical second derivative from the slot formulation of H2.
The same ellipticity witness controls the two sides of the estimate.
-/

public section

open Bundle
open scoped Bundle ContDiff Manifold RealInnerProductSpace

namespace RemovableSingularityLean

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ}

/-- The regularity of each slit fiber is a consequence of bundle
regularity. The metric on the fiber need not be Euclidean in the chart. -/
theorem elliptic_integrand.fiber_contDiffAt (h : elliptic_integrand G)
    (x : N) {v : TangentSpace I₃ x} (hv : v ≠ 0) : ContDiffAt ℝ 3 (G x) v := by
  let ι : TangentSpace I₃ x → TangentBundle I₃ N := fun w => ⟨x, w⟩
  have hi : ContMDiffAt 𝓘(ℝ, TangentSpace I₃ x) ((I₃).prod I₃) 3 ι v := by
    refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_const, ?_⟩
    let e := trivializationAt E3 (fun y : N => TangentSpace I₃ y) x
    have hm : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    have he : (fun w => (e (ι w)).2) = e.continuousLinearMapAt ℝ x :=
      funext fun w => (e.continuousLinearMapAt_apply_of_mem ℝ hm w).symm
    rw [show (fun w => (trivializationAt E3 (fun y : N => TangentSpace I₃ y)
      (ι v).proj (ι w)).2) = _ from he]
    exact contMDiffAt_iff_contDiffAt.mpr (e.continuousLinearMapAt ℝ x).contDiff.contDiffAt
  exact contMDiffAt_iff_contDiffAt.mp ((h.2.1 x v hv).comp v hi)

omit [IsManifold I₃ ∞ N]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
/-- The order-two vertical term in H2 is the ordinary vertical Hessian,
evaluated on the two prescribed vectors. -/
theorem vertical_second (x : N) (v : TangentSpace I₃ x)
    (hc : ContDiffAt ℝ 2 (G x) v) (w : Fin 3 → TangentSpace I₃ x) :
    vertical 0 (vertical 1 (fun y z _ => G y z)) x v w =
      fderiv ℝ (fderiv ℝ (G x)) v (w 0) (w 1) := by
  have hd := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const (w 1) v)
  change fderiv ℝ (fun z => fderiv ℝ (G x) z (w 1)) v (w 0) = _
  rw [hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
    zero_add, ContinuousLinearMap.flip_apply]

/-- A direct single-term consequence of the nine-term H2 sum. -/
theorem mixed_derivatives_bounded.vertical_second_le {x : N} {v : TangentSpace I₃ x}
    {B : ℝ} (hb : mixed_derivatives_bounded G x v B) (hc : ContDiffAt ℝ 2 (G x) v)
    (p q : TangentSpace I₃ x) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    |fderiv ℝ (fderiv ℝ (G x)) v p q| ≤ B := by
  let w : Fin 3 → TangentSpace I₃ x := fun i => if i = 0 then p else q
  have hw (i) : ‖w i‖ = 1 := by unfold w; split <;> assumption
  have he : |vertical 0 (vertical 1 (fun y z _ => G y z)) x v w| ≤ B := by
    have hh := hb (fun _ => w) (fun _ => hw)
    exact le_trans (by
      apply le_add_of_le_of_nonneg _ (abs_nonneg _)
      apply le_add_of_le_of_nonneg _ (abs_nonneg _)
      apply le_add_of_le_of_nonneg _ (abs_nonneg _)
      apply le_add_of_le_of_nonneg _ (abs_nonneg _)
      apply le_add_of_nonneg_left
      positivity) hh
  rw [vertical_second x v hc] at he
  simpa only [w, ite_true, one_ne_zero, ite_false] using he

/-- The same H2 constant controls the Hessian on all pairs. -/
theorem mixed_derivatives_bounded.hessian_le {x : N} {v : TangentSpace I₃ x}
    {B : ℝ} (hb : mixed_derivatives_bounded G x v B) (hc : ContDiffAt ℝ 2 (G x) v)
    (p q : TangentSpace I₃ x) :
    |fderiv ℝ (fderiv ℝ (G x)) v p q| ≤ B * ‖p‖ * ‖q‖ := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have hu (z : TangentSpace I₃ x) (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he := hb.vertical_second_le hc _ _ (hu p hp) (hu q hq)
  rw [map_smul (fderiv ℝ (fderiv ℝ (G x)) v), smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp)),
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hq)),
    inv_mul_le_iff₀ (norm_pos_iff.mpr hp), inv_mul_le_iff₀ (norm_pos_iff.mpr hq)] at he
  rw [mul_comm B, mul_comm (_ * B)]
  exact he

/-- The diagonal Hessian bounds used in the radial and leaf tests.
The upper bound is valid in arbitrary directions. -/
theorem elliptic_integrand.vertical_bounds (h : elliptic_integrand G) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ x : N, ∀ n : TangentSpace I₃ x, ‖n‖ = 1 →
      (l ≤ G x n ∧ G x n ≤ l⁻¹) ∧
      (∀ v, ⟪n, v⟫ = 0 → l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v) ∧
      ∀ v, |fderiv ℝ (fderiv ℝ (G x)) n v v| ≤ l⁻¹ * ‖v‖ ^ 2 := by
  obtain ⟨l, hl, hl', hb⟩ := h.2.2
  refine ⟨l, hl, hl', fun x n hn => ?_⟩
  obtain ⟨hG, hm, ht⟩ := hb x n hn
  refine ⟨hG, ht, fun v => ?_⟩
  have hc := (h.fiber_contDiffAt x (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))).of_le
    (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  rw [sq, ← mul_assoc]
  exact hm.hessian_le hc v v

end RemovableSingularityLean
