/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOArea
public import RemovableSingularityLean.LocalGeometry.JOAreaDual
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Derivative of the reciprocal frame

§2. Differentiate the reciprocal identities in the
coordinate and normal directions. Resolve the resulting vector
using the tangent expansion with the two frames interchanged.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

open Filter Topology

private theorem jo_const_pair_derivative {u v : Plane → Space} {x : Plane} {c : ℝ}
    (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x)
    (he : ∀ᶠ y in 𝓝 x, ⟪u y, v y⟫ = c) (a : Plane) :
    ⟪u x, D v x a⟫ = -⟪v x, D u x a⟫ := by
  have he' : (fun y => ⟪u y, v y⟫) =ᶠ[𝓝 x] Function.const Plane c := he
  have h := fderiv_inner_apply ℝ (hu.differentiableAt one_ne_zero)
    (hv.differentiableAt one_ne_zero) a
  rw [he'.fderiv_eq, fderiv_const, real_inner_comm (v x) (D u x a)] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Differentiate the reciprocal frame without differentiating
a coordinate transition or taking a higher derivative of the normal. -/
theorem jo_dual_derivative {X N : Plane → Space} {x : Plane}
    (hc : ContDiffAt ℝ 2 X x) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hn : ‖N x‖ = 1) (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (e i)⟫ = 0)
    (hN : ContDiffAt ℝ 1 N x) (j i : Fin 2) :
    D (joDual X i) x (e j) =
      -(∑ k, ⟪joDual X i x, D (D X) x (e j) (e k)⟫ • joDual X k x) -
        ⟪joDual X i x, D N x (e j)⟫ • N x := by
  obtain ⟨hY, hy, hd⟩ := jo_dual hc hi.self_of_nhds ht.self_of_nhds
  let V := D (joDual X i) x (e j)
  let T := fun k y => D X y (e k)
  have he (k) : ⟪T k x, V⟫ = -⟪joDual X i x, D (D X) x (e j) (e k)⟫ := by
    have hc' : ContDiffAt ℝ 1 (T k) x :=
      (hc.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
    have hdr : ∀ᶠ y in 𝓝 x, ⟪T k y, joDual X i y⟫ = if i = k then (1:ℝ) else 0 := by
      filter_upwards [hc.eventually (by simp), hi, ht] with y hcy hiy hty
      rw [real_inner_comm]
      exact (jo_dual hcy hiy hty).2.2 i k
    have h := jo_const_pair_derivative hc' (hY i) hdr (e j)
    unfold T at h
    rw [jo_column_derivative hc] at h
    exact h
  have hen : ⟪N x, V⟫ = -⟪joDual X i x, D N x (e j)⟫ := by
    refine jo_const_pair_derivative hN (hY i) (c := 0) ?_ (e j)
    filter_upwards [hc.eventually (by simp), hi, ht] with y hcy hiy hty
    exact (jo_dual hcy hiy hty).2.1 i
  have hswap (k l) : ⟪T k x, joDual X l x⟫ = if k = l then (1:ℝ) else 0 := by
    rw [real_inner_comm]
    simpa only [eq_comm] using hd l k
  have hex := jo_dual_expand (T := fun k => joDual X k x) (Y := fun k => T k x)
    hn hy ht.self_of_nhds hswap V
  simp only [he, hen, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add] at hex
  exact eq_sub_of_add_eq hex.symm

end RemovableSingularityLean.LocalGeometry
