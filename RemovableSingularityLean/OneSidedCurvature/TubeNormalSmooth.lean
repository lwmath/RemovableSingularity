/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalImplicit
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-!
# Differentiability of the normal intersection height

§2 and §6. The derivative in the height variable
stays away from zero by the product of the two slope bounds.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_normal_smooth {u v : Plane → ℝ}
    (hu : ∀ z ∈ ball 0 1, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ ball 0 1, ContDiffAt ℝ 2 v z)
    (hd : ∀ z ∈ ball 0 1, ‖fderiv ℝ v z‖ ≤ 2)
    (hp : ∀ z ∈ ball 0 1, ‖gradient u z‖ ≤ 1 / 4)
    {t : Plane → ℝ}
    (ht : ∀ z ∈ ball 0 (1 / 2),
      z - t z • gradient u z ∈ ball 0 1 ∧ v (z - t z • gradient u z) = u z + t z ∧
      ∀ s : ℝ, z - s • gradient u z ∈ ball 0 1 →
        v (z - s • gradient u z) = u z + s → s = t z) :
    ∀ x ∈ ball 0 (1 / 2), ContDiffAt ℝ 1 t x := by
  intro x hx
  let X := fun z : Plane × ℝ => z.1 - z.2 • gradient u z.1
  let R := fun z : Plane × ℝ => u z.1 + z.2 - v (X z)
  have hx' : x ∈ ball (0:Plane) 1 := ball_subset_ball (by norm_num) hx
  have hc : ContDiffAt ℝ 1 (gradient u) x :=
    (toDual ℝ Plane).symm.toContinuousLinearMap.contDiff.contDiffAt.comp x
      ((hu x hx').fderiv_right (m := 1) (by decide))
  have hX : ContDiffAt ℝ 1 X (x,t x) :=
    contDiffAt_fst.sub (contDiffAt_snd.smul (hc.comp (f := Prod.fst) (x,t x) contDiffAt_fst))
  have hux : ContDiffAt ℝ 1 u x := (hu x hx').of_le (by norm_num)
  have hm : X (x,t x) ∈ ball (0:Plane) 1 := (ht x hx).1
  have hvx : ContDiffAt ℝ 1 v (X (x,t x)) := (hv _ hm).of_le (by norm_num)
  have hR : ContDiffAt ℝ 1 R (x,t x) :=
    ((hux.comp (f := Prod.fst) (x,t x) contDiffAt_fst).add contDiffAt_snd).sub (hvx.comp (x,t x) hX)
  let d := fderiv ℝ v (X (x,t x)) (-gradient u x)
  have hdx : HasDerivAt (fun s => X (x,s)) (-gradient u x) (t x) := by
    simpa only [X,one_smul] using
      (((hasDerivAt_id' (t x)).smul_const (gradient u x)).const_sub x)
  have hdR : HasDerivAt (fun s => R (x,s)) (1 - d) (t x) :=
    ((hasDerivAt_id' (t x)).const_add (u x)).sub
      ((hvx.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (t x) hdx)
  have hd' : d ≤ 1 / 2 := by
    have H := (fderiv ℝ v (X (x,t x))).le_of_opNorm_le (hd _ hm) (-gradient u x)
    change ‖d‖ ≤ _ at H
    rw [Real.norm_eq_abs,norm_neg] at H
    linarith only [H,hp x hx',le_abs_self d]
  refine tube_normal_implicit one_ne_zero hR (sub_eq_zero.mpr (ht x hx).2.1.symm)
    ?_ (by linarith only [hd'] : 1 - d ≠ 0) hdR
  have hfst : ContinuousAt (Prod.fst : Plane × ℝ → Plane) (x,t x) := continuousAt_fst
  filter_upwards [hfst.eventually (isOpen_ball.eventually_mem hx),
    hX.continuousAt.eventually (isOpen_ball.eventually_mem hm)] with z hz hz'
  intro h
  exact (ht z.1 hz).2.2 z.2 hz' (sub_eq_zero.mp h).symm

end RemovableSingularityLean.OneSidedCurvature
