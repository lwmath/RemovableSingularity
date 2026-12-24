/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionCoverSphere
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform direction error for the implicit level disks

§3. The spatial gradient of the graph is evaluated at the
moving disk label. Bound the label derivative by the slope of the graph
and the differential of the reference height. Then restrict the joint
derivative to normalized direction coordinates at fixed position.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Metric NormedSpace
open scoped RealInnerProductSpace

local notation "Z" => (fun y : E3 × E3 => ⟪normalize (Prod.snd y), Prod.fst y⟫)

private theorem level_reference_bounds :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x d : E3, ‖x‖ < 1 / 4 → ‖d‖ = 1 →
      DifferentiableAt ℝ Z (x, d) ∧ ‖fderiv ℝ Z (x, d)‖ ≤ M ∧
      DifferentiableAt ℝ (normalize : E3 → E3) d ∧
      ‖fderiv ℝ (normalize : E3 → E3) d‖ ≤ M := by
  have hn (d : E3) (hd : ‖d‖ = 1) : ContDiffAt ℝ 1 (normalize : E3 → E3) d := by
    have h := hd.trans_ne one_ne_zero
    exact ((contDiffAt_norm ℝ (norm_ne_zero_iff.mp h)).inv h).smul contDiffAt_id
  have hz (x d : E3) (hd : ‖d‖ = 1) : ContDiffAt ℝ 1 Z (x, d) :=
    ((hn d hd).comp (x, d) (f := Prod.snd) contDiffAt_snd).inner ℝ contDiffAt_fst
  have h₁ : ContinuousOn (fderiv ℝ Z) (closedBall 0 (1 / 4) ×ˢ sphere 0 1) := by
    rintro ⟨x, d⟩ ⟨_, hd⟩
    exact ((hz x d (mem_sphere_zero_iff_norm.mp hd)).continuousAt_fderiv
      one_ne_zero).continuousWithinAt
  have h₂ : ContinuousOn (fderiv ℝ (normalize : E3 → E3)) (sphere 0 1) := by
    intro d hd
    exact ((hn d (mem_sphere_zero_iff_norm.mp hd)).continuousAt_fderiv
      one_ne_zero).continuousWithinAt
  obtain ⟨A, hA⟩ :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).exists_bound_of_continuousOn h₁
  obtain ⟨B, hB⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn h₂
  refine ⟨max 1 (max A B), le_max_left _ _, fun x d hx hd => ?_⟩
  have hd' := mem_sphere_zero_iff_norm.mpr hd
  exact ⟨(hz x d hd).differentiableAt one_ne_zero,
    (hA (x, d) ⟨mem_closedBall_zero_iff.mpr hx.le, hd'⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _)),
    (hn d hd).differentiableAt one_ne_zero,
    (hB d hd').trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private theorem level_moving_gradient_bound
    {W : (E3 × E3) × ℝ → ℝ} {u : E3 × E3 → ℝ} {G : (E3 × E3) × ℝ → E3}
    {p : E3 × E3} {M : ℝ} (hM : 1 ≤ M)
    (hz : DifferentiableAt ℝ Z p) (hz' : ‖fderiv ℝ Z p‖ ≤ M)
    (hu : DifferentiableAt ℝ u p) (hW : DifferentiableAt ℝ W (p, u p))
    (hb : ‖fderiv ℝ W (p, u p)‖ ≤ 2) (ht : 1 / 2 ≤ fderiv ℝ W (p, u p) (0, 1))
    (he : ∀ᶠ y in 𝓝 p, W (y, u y) = Z y) (hG : DifferentiableAt ℝ G (p, u p)) :
    ‖fderiv ℝ (fun y => G (y, u y)) p‖ ≤ ‖fderiv ℝ G (p, u p)‖ * (2 * (M + 2)) := by
  have hp := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ht
  have hfixed := hW.hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (u p) p))
  have hnum : ‖fderiv ℝ (fun y => Z y - W (y, u p)) p‖ ≤ M + 2 := by
    erw [(hz.hasFDerivAt.sub hfixed).fderiv]
    refine (norm_sub_le _ _).trans (add_le_add hz' ?_)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (max_le ContinuousLinearMap.norm_id_le zero_le_one)).trans hb
  refine (derivative_on_implicit_disk_le hu hz hW hp he hG).trans
    (mul_le_mul_of_nonneg_left (max_le (by linarith only [hM]) ?_) (norm_nonneg _))
  apply (div_le_iff₀ hp).mpr
  have h := mul_le_mul_of_nonneg_left ht (by linarith only [hM] : 0 ≤ 2 * (M + 2))
  linarith only [hnum, h]

/-- A common smallness threshold for the spatial gradient and its joint
derivative suffices for the direction estimate at every point and direction. -/
theorem level_direction_bound {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (W : (E3 × E3) × ℝ → ℝ) (u : E3 × E3 → ℝ) (x d : E3),
      let p := (x, d)
      let q := (p, u p)
      let G := fun z : (E3 × E3) × ℝ => gradient (fun y => W ((y, z.1.2), z.2)) z.1.1
      ‖x‖ < 1 / 4 → ‖d‖ = 1 → DifferentiableAt ℝ u p → DifferentiableAt ℝ W q →
      ‖fderiv ℝ W q‖ ≤ 2 → 1 / 2 ≤ fderiv ℝ W q (0, 1) →
      (∀ᶠ y in 𝓝 p, W (y, u y) = ⟪normalize y.2, y.1⟫) →
      DifferentiableAt ℝ G q → ‖G q‖ < η → ‖fderiv ℝ G q‖ < η →
      (∀ᶠ y in 𝓝 p, sphereDiskNormal u y = normalize (normalize y.2 - G (y, u y))) →
      directionError (sphereDiskNormal u ∘ Prod.mk x) d < ζ := by
  obtain ⟨M, hM, href⟩ := level_reference_bounds
  obtain ⟨δ, hδ, hclose⟩ := directionError_of_normalized_graph E3 hζ
  have hM' := zero_lt_one.trans_le hM
  have hc : 0 < 2 * (M + 2) * M := by positivity
  refine ⟨min δ (δ / (2 * (M + 2) * M)), lt_min hδ (div_pos hδ hc), ?_⟩
  intro W u x d p q G hx hd hu hW hb ht he hG hsmall hderiv hnormal
  obtain ⟨hz, hz', hn, hn'⟩ := href x d hx hd
  let J := fun y : E3 × E3 => G (y, u y)
  let B := fun b : E3 => (x, normalize b)
  have heq : B d = p := by simp only [B, p, normalize_eq_self_of_norm_eq_one hd]
  have hJ : DifferentiableAt ℝ J p :=
    (hG.hasFDerivAt.comp p (g := G) (f := fun y => (y, u y))
      ((hasFDerivAt_id p).prodMk hu.hasFDerivAt)).differentiableAt
  have hJ' : ‖fderiv ℝ J p‖ ≤ ‖fderiv ℝ G q‖ * (2 * (M + 2)) :=
    level_moving_gradient_bound hM hz hz' hu hW hb ht he hG
  have hB := (hasFDerivAt_const x d).prodMk hn.hasFDerivAt
  have hB' : ‖fderiv ℝ B d‖ ≤ M := by
    erw [hB.fderiv, ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero]
    exact max_le hM'.le hn'
  have hcomp : HasFDerivAt (J ∘ B) ((fderiv ℝ J p).comp (fderiv ℝ B d)) d := by
    have h₁ : HasFDerivAt J (fderiv ℝ J p) (B d) := by rw [heq]; exact hJ.hasFDerivAt
    exact h₁.comp d hB.differentiableAt.hasFDerivAt
  refine hclose _ (J ∘ B) d hd hcomp.differentiableAt ?_ ?_ ?_
  · have hlim : Tendsto B (𝓝 d) (𝓝 p) := by rw [← heq]; exact hB.continuousAt
    filter_upwards [hlim.eventually hnormal] with b h
    change sphereDiskNormal u (B b) = normalize (normalize (normalize b) - J (B b)) at h
    rw [normalize_normalize] at h
    exact h
  · rw [Function.comp_apply, heq]
    exact (lt_min_iff.mp hsmall).1
  · rw [hcomp.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt
      ((mul_le_mul hJ' hB' (norm_nonneg _) ((norm_nonneg _).trans hJ')).trans_lt ?_)
    rw [mul_assoc]
    exact (lt_div_iff₀ hc).mp (lt_min_iff.mp hderiv).2

end RemovableSingularityLean.FiniteGenus
