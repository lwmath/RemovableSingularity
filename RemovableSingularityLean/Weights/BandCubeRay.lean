/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeCover
public import RemovableSingularityLean.Weights.BandTiltActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Restricting the two line counts to the same cube

§6. At an interior center every sufficiently short hit
occurs on a label whose vertical point lies in the cube. The same
lemma also treats the vertical direction with zero horizontal part.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric OneSidedCurvature LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {S : Set E3} {c e : E3} {j : Plane →ₗᵢ[ℝ] E3}
  {a L p t : ℝ} {u : Fin 3 → ℝ} {v : ℝ → Plane → ℝ}

private theorem band_ray_coordinates {y z w : Plane} {b q h s : ℝ}
    (ha : 0 < a) (he : ‖e‖ = 1) (hj : ∀ l, ⟪e,l⟫ = 0 ↔ ∃ z, j z = l)
    (H : c + a • (j z + h • e) = c + a • (j y + q • e) + (a*s) • (j w + b • e)) :
    z = y + s • w ∧ q + s*b = h := by
  rw [mul_smul a s,add_assoc,← smul_add,smul_add s,add_add_add_comm,
    ← map_smul,← map_add,← mul_smul,← add_smul] at H
  have H' := congrArg (fun l : E3 => a⁻¹ • l) (add_left_cancel H)
  simp only [inv_smul_smul₀ ha.ne'] at H'
  have H₁ := congrArg (fun l : E3 => ⟪e,l⟫) H'
  have hperp (x : Plane) : ⟪e,j x⟫ = 0 := (hj _).mpr ⟨x,rfl⟩
  simp only [inner_add_right,hperp,zero_add,real_inner_smul_right,
    real_inner_self_eq_norm_sq,he,one_pow,mul_one] at H₁
  rw [H₁] at H'
  exact ⟨j.injective (add_right_cancel H'),H₁.symm⟩


/-- The finite list is exactly the entire line in the cube. Its
coordinate is in units of the radius of c and is independent of
the atom chosen later as the center. -/
theorem band_cube_fiber (ha : 0 < a) (hc : 0 < ‖c‖) (hv : bandCommonList S c e a L j v)
    (hcover : ∀ z ∈ S, bandCube p t u z = bandCube p t u c →
      ∃ s ∈ bandAtoms S c e L, |s| ≤ L/8 ∧
        ∃ y ∈ ball (0:Plane) (1/4), c + a • (j y + v s y • e) = z)
    {y : Plane} (hy : y ∈ ball 0 (1/4)) :
    let X := fun s => c + a • (j y + v s y • e)
    let F := {s ∈ bandAtoms S c e L | bandCube p t u (X s) = bandCube p t u c}
    let z := fun s => a*v s y/‖c‖
    let Y := fun b : ℝ => c + a • j y + (b*‖c‖) • e
    F.Finite ∧ StrictMonoOn z F ∧ (∀ s, Y (z s) = X s) ∧
      z '' F = {b | Y b ∈ S ∧ bandCube p t u (Y b) = bandCube p t u c} := by
  intro X F z Y
  obtain ⟨he,hj,hfin,_,_,_,hu,ho⟩ := hv
  have hy' : y ∈ ball (0:Plane) 1 := ball_subset_ball (by norm_num) hy
  have H (s) : Y (z s) = X s := by
    unfold Y z X
    rw [div_mul_cancel₀ _ hc.ne',mul_smul,smul_add,add_assoc]
  have hsub : F ⊆ bandAtoms S c e L := fun _ h => h.1
  refine ⟨hfin.subset hsub,?_,H,?_⟩
  · intro l hl m hm h
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (ho y hy' (hsub hl) (hsub hm) h) ha) hc
  ext b
  constructor
  · rintro ⟨s,hs,rfl⟩
    rw [mem_ofPred_eq,H]
    exact ⟨((hu s hs.1).1.2.2 _ hy').1,hs.2⟩
  rintro ⟨hm,hc'⟩
  obtain ⟨s,hs,_,w,_,hw⟩ := hcover _ hm hc'
  have heq : c + a • (j w + v s w • e) =
      c + a • (j y + (0:ℝ) • e) + (a*(b*‖c‖/a)) • (j 0 + (1:ℝ) • e) := by
    rw [zero_smul,add_zero,mul_div_cancel₀ _ ha.ne',map_zero,one_smul,zero_add]
    exact hw
  obtain ⟨hw',hb⟩ := band_ray_coordinates ha he hj heq
  rw [smul_zero,add_zero] at hw'
  rw [hw',zero_add,mul_one] at hb
  have hz : z s = b := by
    unfold z
    rw [← hb,mul_div_cancel₀ _ ha.ne',mul_div_cancel_right₀ _ hc.ne']
  refine ⟨s,⟨hs,?_⟩,hz⟩
  rwa [← H,hz]

theorem band_cube_ray (ha : 0 < a) (hv : bandCommonList S c e a L j v)
    (hcover : ∀ z ∈ S, bandCube p t u z = bandCube p t u c →
      ∃ s ∈ bandAtoms S c e L, |s| ≤ L/8 ∧
        ∃ y ∈ ball (0:Plane) (1/4), c + a • (j y + v s y • e) = z)
    {r : ℝ} {y w : Plane} {b R : ℝ} {τ : ℝ → ℝ}
    (hn : ‖j w + b • e‖ = 1) :
    let x := c + a • (j y + v r y • e)
    let n := j w + b • e
    let V := {s ∈ bandAtoms S c e L |
      bandCube p t u (c + a • (j y + v s y • e)) = bandCube p t u c}
    (∀ z, ‖x-z‖ ≤ 2*R → bandCube p t u z = bandCube p t u c) →
    (∀ s ∈ bandAtoms S c e L, x + (a*τ s) • n ∈ S ∧
      |v s y - v r y| ≤ 2 * |τ s| ∧
      ∀ h : ℝ, y + h • w ∈ ball 0 1 → v r y + h*b = v s (y + h • w) → h = τ s) →
    ∀ h : ℝ, |a*h| ≤ R → (x + (a*h) • n ∈ S ↔ ∃ s ∈ V, h = τ s) := by
  intro x n V hint hh h hR
  constructor
  · intro hm
    have hc : bandCube p t u (x + (a*h) • n) = bandCube p t u c := by
      apply hint
      rw [norm_sub_rev,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,show ‖n‖ = 1 from hn,mul_one]
      linarith only [hR,abs_nonneg (a*h)]
    obtain ⟨s,hs,_,z,hz,hz'⟩ := hcover _ hm hc
    obtain ⟨rfl',hh'⟩ := band_ray_coordinates ha hv.1 hv.2.1 hz'
    rw [rfl'] at hz hh'
    have hτ := (hh s hs).2.2 _ (ball_subset_ball (by norm_num) hz) hh'
    refine ⟨s,⟨hs,hint _ ?_⟩,hτ⟩
    unfold x
    rw [add_sub_add_left_eq_sub,← smul_sub,add_sub_add_left_eq_sub,← sub_smul,
      norm_smul,norm_smul,hv.1,mul_one,Real.norm_of_nonneg ha.le,Real.norm_eq_abs,abs_sub_comm]
    have hh₁ := (hh s hs).2.1
    rw [← hτ] at hh₁
    rw [abs_mul,abs_of_pos ha] at hR
    linarith only [mul_le_mul_of_nonneg_left hh₁ ha.le,hR]
  rintro ⟨s,hs,rfl⟩
  exact (hh s hs.1).1

end RemovableSingularityLean.Weights
