/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOAreaBase
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Differentiating the area density of a C² patch

§2. Differentiate the two-dimensional Gram
determinant and resolve tangential components using the dual frame.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- Coordinate derivative of a tangent column. -/
theorem jo_column_derivative {X : Plane → Space} {x : Plane}
    (hc : ContDiffAt ℝ 2 X x) (v w : Plane) :
    D (fun y => D X y v) x w = D (D X) x w v := by
  have hd := ((hc.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
  rw [hd.fderiv]
  simp

private theorem jo_area_algebra {n : Space} {T Y : Fin 2 → Space}
    (hn : ‖n‖ = 1) (ht : ∀ i, ⟪n, T i⟫ = 0) (hy : ∀ i, ⟪n, Y i⟫ = 0)
    (hd : ∀ i j, ⟪Y i, T j⟫ = if i = j then 1 else 0) (V : Fin 2 → Space) :
    let G := fun i j => ⟪T i, T j⟫
    let H := fun i j => ⟪T i, V j⟫ + ⟪V i, T j⟫
    G 0 0 * H 1 1 + G 1 1 * H 0 0 - (G 0 1 * H 0 1 + G 0 1 * H 0 1) =
      2 * (G 0 0 * G 1 1 - G 0 1 * G 0 1) * ∑ i, ⟪Y i, V i⟫ := by
  intro G H
  have he (i j : Fin 2) :
      ⟪V j, T i⟫ = ⟪Y 0, V j⟫ * G 0 i + ⟪Y 1, V j⟫ * G 1 i := by
    have h := congrArg (fun z => ⟪z, T i⟫) (jo_dual_expand hn ht hy hd (V j))
    simpa only [Fin.sum_univ_two, inner_add_left, inner_sub_left,
      real_inner_smul_left, ht, mul_zero, sub_zero] using h.symm
  have he' (i j : Fin 2) : ⟪T i, V j⟫ = ⟪V j, T i⟫ := real_inner_comm _ _
  have hs : G 1 0 = G 0 1 := real_inner_comm _ _
  simp only [H, he', he, hs, Fin.sum_univ_two]
  ring

/-- The area density in a regular C² patch is positive and C¹.
Its logarithmic derivative is the contraction of the coordinate
second derivatives with the reciprocal tangent vectors. -/
theorem jo_area {X N : Plane → Space} {Y : Fin 2 → Plane → Space} {x : Plane}
    (hc : ContDiffAt ℝ 2 X x) (hn : ‖N x‖ = 1) (ht : ∀ i, ⟪N x, D X x (e i)⟫ = 0)
    (hy : ∀ i, ⟪N x, Y i x⟫ = 0)
    (hd : ∀ i j, ⟪Y i x, D X x (e j)⟫ = if i = j then 1 else 0) :
    0 < joArea X x ∧ ContDiffAt ℝ 1 (joArea X) x ∧
    ∀ k, D (joArea X) x (e k) = joArea X x * ∑ i, ⟪Y i x, D (D X) x (e k) (e i)⟫ := by
  have hi := jo_dual_injective (Y := fun i => Y i x) hd
  have hp := gapJac_pos hi
  have hA := jo_area_smooth hc hi
  refine ⟨hp, hA, fun k => ?_⟩
  let T := fun i (y : Plane) => D X y (e i)
  let G := fun i j y => ⟪T i y, T j y⟫
  have ht' (i) : DifferentiableAt ℝ (T i) x :=
    ((hc.fderiv_right (m := 1) (by decide)).clm_apply
      (contDiffAt_const (c := e i))).differentiableAt one_ne_zero
  have hg (i j) : DifferentiableAt ℝ (G i j) x := (ht' i).inner ℝ (ht' j)
  have he (i j) : D (G i j) x (e k) =
      ⟪T i x, D (D X) x (e k) (e j)⟫ + ⟪D (D X) x (e k) (e i), T j x⟫ := by
    unfold G
    rw [fderiv_inner_apply ℝ (ht' i) (ht' j)]
    unfold T
    rw [jo_column_derivative hc, jo_column_derivative hc]
  have h := hA.differentiableAt one_ne_zero
  have hd' := congrArg (fun f : Plane → ℝ => D f x (e k))
    (show (fun y => joArea X y * joArea X y) =
      (fun y => G 0 0 y * G 1 1 y - G 0 1 y * G 0 1 y) from funext (jo_area_square X))
  have hm (i j k l) : DifferentiableAt ℝ (fun y => G i j y * G k l y) x :=
    (hg i j).mul (hg k l)
  rw [fderiv_fun_mul h h, fderiv_fun_sub (hm 0 0 1 1) (hm 0 1 0 1),
    fderiv_fun_mul (hg 0 0) (hg 1 1), fderiv_fun_mul (hg 0 1) (hg 0 1)] at hd'
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, he] at hd'
  have ha := jo_area_algebra (Y := fun i => Y i x) (T := fun i => T i x)
    hn ht hy hd (fun i => D (D X) x (e k) (e i))
  have hz : 2 * joArea X x * D (joArea X) x (e k) =
      2 * (joArea X x * joArea X x) * ∑ i, ⟪Y i x, D (D X) x (e k) (e i)⟫ := by
    rw [jo_area_square]
    exact Eq.trans (by ring)
      (hd'.trans ha)
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℝ)) hp.ne')
  exact hz.trans (by ring)

end RemovableSingularityLean.LocalGeometry
