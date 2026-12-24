/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Uniform bounds on chart lifts and projected normals

§2. Pair the projection of the transformed vector with
the lift of the same Euclidean vector. Orthogonality to the normal makes
this pairing independent of the discarded component.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set
open scoped Bundle ContDiff InnerProductSpace Manifold

local notation "I₃" => 𝓘(ℝ, E3)

private theorem norm_le_of_unit_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : ℝ} (hM : 0 ≤ M) (L : E3 →L[ℝ] V)
    (h : ∀ v ∈ Metric.sphere (0 : E3) 1, ‖L v‖ ≤ M) : ‖L‖ ≤ M := by
  refine L.opNorm_le_bound hM ?_
  intro v
  by_cases hv : v = 0
  · simp only [hv, map_zero, norm_zero, mul_zero, le_refl]
  have hu := h (NormedSpace.normalize v)
    (mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hv))
  calc
    ‖L v‖ = ‖L (‖v‖ • NormedSpace.normalize v)‖ := by rw [NormedSpace.norm_smul_normalize]
    _ = ‖v‖ * ‖L (NormedSpace.normalize v)‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ M * ‖v‖ := by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)

/-- Pairing dual lifts against one another gives a lower bound from an
upper bound on the opposite lift. -/
theorem norm_le_mul_of_inner_eq_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {M : ℝ} (hM : 0 ≤ M) {w : E3} {a b : V} (hp : inner ℝ a b = ‖w‖ ^ 2)
    (hb : ‖b‖ ≤ M * ‖w‖) : ‖w‖ ≤ M * ‖a‖ := by
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    exact mul_nonneg hM (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw)
  rw [← sq, ← hp, mul_comm M, mul_assoc]
  exact (real_inner_le_norm a b).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {k : Set E3}

/-- A common bound for both lifts on the entire compact subchart. -/
theorem chart_lift_norm_bounds
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hk : IsCompact k) (hsub : k ⊆ e.target) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ y ∈ k, ‖chartLift e y‖ ≤ M ∧ ‖chartNormal e y‖ ≤ M := by
  let f := fun p : E3 × E3 => ‖chartLift e p.1 p.2‖ + ‖chartNormal e p.1 p.2‖
  have hc : ContinuousOn f (k ×ˢ Metric.sphere (0 : E3) 1) := by
    rintro ⟨y, v⟩ h
    have hu := contMDiffAt_chartLift hs (p := (y, v)) contDiffAt_fst contDiffAt_snd (hsub h.1)
    have hv := contMDiffAt_chartNormal he hs (hsub h.1) v
    unfold f
    simp only [norm_eq_sqrt_real_inner]
    exact ((hu.inner_bundle hu).continuousAt.sqrt.add
      (hv.inner_bundle hv).continuousAt.sqrt).continuousWithinAt
  obtain ⟨C, hC⟩ := (hk.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hc
  refine ⟨max 1 C, le_max_left _ _, fun y hy => ?_⟩
  have hM : 0 ≤ max 1 C := zero_le_one.trans (le_max_left _ _)
  have h (v) (hv : v ∈ Metric.sphere (0 : E3) 1) :
      ‖chartLift e y v‖ + ‖chartNormal e y v‖ ≤ max 1 C :=
    (le_abs_self _).trans ((hC (y, v) ⟨hy, hv⟩).trans (le_max_right _ _))
  exact ⟨norm_le_of_unit_bound hM _ fun v hv =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (h v hv),
    norm_le_of_unit_bound hM _ fun v hv =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (h v hv)⟩

/-- The orthogonal projection in the Riemannian fiber retains a uniform
fraction of the Euclidean length on vectors perpendicular to the normal. -/
theorem chart_projected_length_lower_bound
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hk : IsCompact k) (hsub : k ⊆ e.target) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ k, ∀ n w : E3, inner ℝ n w = 0 →
      c * ‖w‖ ≤ ‖(ℝ ∙ chartNormal e y n)ᗮ.orthogonalProjectionOnto (chartNormal e y w)‖ := by
  obtain ⟨M, hM, hb⟩ := chart_lift_norm_bounds he hs hk hsub
  have hM' := zero_lt_one.trans_le hM
  refine ⟨M⁻¹, inv_pos.mpr hM', fun y hy n w h => ?_⟩
  let Q := (ℝ ∙ chartNormal e y n)ᗮ
  have hw : chartLift e y w ∈ Q := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    ((inner_chartNormal_chartLift he hs (hsub hy) n w).trans h)
  let u : Q := ⟨chartLift e y w, hw⟩
  rw [inv_mul_le_iff₀ hM']
  apply norm_le_mul_of_inner_eq_sq hM'.le (b := u)
  · rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact (inner_chartNormal_chartLift he hs (hsub hy) w w).trans (real_inner_self_eq_norm_sq _)
  · exact (chartLift e y).le_of_opNorm_le (hb y hy).1 w

end RemovableSingularityLean.LocalGeometry
