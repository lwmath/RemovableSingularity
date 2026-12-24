/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalSmooth
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalDirection
import RemovableSingularityLean.OneSidedCurvature.TubeNormalRoot
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Positive C¹ height along the actual unit normal

§2 and §6. Convert the vertical component of the
intersection into signed distance in the graph units. The same
height and the same two profiles work on the entire half disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1 / 2)

theorem tube_normal_height {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v : Plane → ℝ} {a : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u) (hv : tubeWallUnit T c e a i v)
    (hp : ∀ z ∈ ball 0 1, ‖gradient u z‖ ≤ 1 / 4)
    (hgap : ∀ z ∈ D, v z - u z ∈ Ioc (0:ℝ) (1 / 4)) :
    let g := fun x => c + a • (i x + u x • e)
    let N := fun x => e - i (gradient u x)
    ∃ t : Plane → ℝ,
      let H := fun x => t x * ‖N x‖
      ∀ x ∈ D,
        t x ∈ Ioc (0:ℝ) (2 * (v x - u x)) ∧
        x - t x • gradient u x ∈ ball 0 1 ∧ v (x - t x • gradient u x) = u x + t x ∧
        ContDiffAt ℝ 1 t x ∧ ContDiffAt ℝ 1 H x ∧ H x ∈ Ioc (0:ℝ) (6 * (v x - u x)) ∧
        (normalize (N x) = gapBaseNormal T (g x) (g x) ∨
          normalize (N x) = -gapBaseNormal T (g x) (g x)) ∧
        g x + (a * H x) • normalize (N x) ∈ T := by
  intro g N
  have hsub : D ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have h (x) (hx : x ∈ D) := tube_normal_root hx (hp _ (hsub hx)) hv.1 hv.2.1 (hgap x hx)
  choose! t ht hball hroot huniq using h
  have hreg := tube_normal_smooth (t := t) hu.1 hv.1 hv.2.1 hp
    (fun x hx => ⟨hball x hx,hroot x hx,huniq x hx⟩)
  refine ⟨t,?_⟩
  intro H x hx
  obtain ⟨h₁,h₃,hdir⟩ := tube_normal_direction hT ha he hi hu (hsub hx)
  have hn : 0 < ‖N x‖ := zero_lt_one.trans_le h₁
  have hc : ContDiffAt ℝ 1 (gradient u) x :=
    (toDual ℝ Plane).symm.toContinuousLinearMap.contDiff.contDiffAt.comp x
      ((hu.1 x (hsub hx)).fderiv_right (m := 1) (by decide))
  have hN : ContDiffAt ℝ 1 N x := contDiffAt_const.sub
    (i.toContinuousLinearMap.contDiff.contDiffAt.comp x hc)
  have hh : ContDiffAt ℝ 1 H x := (hreg _ hx).mul (hN.norm ℝ (norm_pos_iff.mp hn))
  refine ⟨ht x hx,hball x hx,hroot x hx,hreg x hx,hh,
    ⟨mul_pos (ht x hx).1 hn,?_⟩,hdir,?_⟩
  · have hb : ‖N x‖ ≤ 3 := h₃
    unfold H
    linarith only [(ht x hx).2,mul_le_mul_of_nonneg_left hb (ht x hx).1.le]
  have heq : g x + (a * H x) • normalize (N x) =
      c + a • (i (x - t x • gradient u x) + v (x - t x • gradient u x) • e) := by
    unfold H g
    rw [← mul_assoc,mul_smul (a * t x),norm_smul_normalize,mul_smul,add_assoc,← smul_add,
      map_sub,map_smul,hroot x hx,add_smul]
    unfold N
    rw [smul_sub]
    congr 2
    abel
  rw [heq]
  exact (hv.2.2 _ (hball x hx)).1

end RemovableSingularityLean.OneSidedCurvature
