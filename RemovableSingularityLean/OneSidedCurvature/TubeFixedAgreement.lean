/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedComponents
import RemovableSingularityLean.OneSidedCurvature.TubeNormalRoot

/-!
# Uniqueness in physical and signed coordinates

§2 and §6. Any signed solution with feet in the
original disk agrees with the lift on the open half disk. This
identifies the derivatives as well, regardless of extensions of
the two functions outside the disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1 / 2)

theorem tube_fixed_agreement {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v H t : Plane → ℝ} {a : ℝ} (he : ‖e‖ = 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) (hv : tubeWallUnit T c e a i v)
    (hb : ∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4))
    (hH : ∀ x ∈ D,
      let s := H x / ‖e - i (gradient u x)‖
      x - s • gradient u x ∈ ball 0 1 ∧ v (x - s • gradient u x) = u x + s)
    (ht : ∀ x ∈ D,
      let y := x + t x • graphNormalHorizontal (fderiv ℝ u x)
      y ∈ ball 0 1 ∧ u x + t x * graphNormalVertical (fderiv ℝ u x) = v y) :
    EqOn H t D ∧ EqOn (fderiv ℝ H) (fderiv ℝ t) D := by
  have heq : EqOn H t D := by
    intro x hx
    have hx' : x ∈ ball (0:Plane) 1 := ball_subset_ball (by norm_num) hx
    have hu : ‖gradient u x‖ ≤ 1 / 4 := by
      rw [gradient,(toDual ℝ Plane).symm.norm_map]
      exact (hb x hx').1.trans (by norm_num)
    obtain ⟨_,_,_,_,huniq⟩ := tube_normal_root hx hu hv.1 hv.2.1 (hb x hx').2.2
    have ht' := ht x hx
    obtain ⟨h₁,h₂⟩ := tube_fixed_components he hi u x (t x)
    dsimp only at ht'
    rw [h₁,h₂] at ht'
    have h := (huniq _ (hH x hx).1 (hH x hx).2).trans (huniq _ ht'.1 ht'.2.symm).symm
    have hn : 0 < ‖e - i (gradient u x)‖ := by
      have hh := abs_real_inner_le_norm e (e - i (gradient u x))
      rw [inner_sub_right,(hi _).mpr ⟨gradient u x,rfl⟩,real_inner_self_eq_norm_sq,
        he,one_pow,sub_zero,abs_one,one_mul] at hh
      exact zero_lt_one.trans_le hh
    exact (div_left_inj₀ hn.ne').mp h
  refine ⟨heq,?_⟩
  intro x hx
  have h : H =ᶠ[𝓝 x] t := (isOpen_ball.eventually_mem hx).mono fun _ hz => heq hz
  exact h.fderiv_eq

end RemovableSingularityLean.OneSidedCurvature
