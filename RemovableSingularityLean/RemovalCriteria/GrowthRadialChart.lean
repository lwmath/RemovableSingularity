/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVDiv
public import RemovableSingularityLean.LocalGeometry.SVShape

/-!
# Radial divergence in a surface chart

§3. Pair the position vector with tangent vectors in the
chart divergence formula. The derivative of this covector has trace
two on the tangent plane.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric LocalGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem growth_radial_chart {M : Set E3} {N : E3 → E3} (p : SVPatch M N)
    {x : Plane} (hx : x ∈ ball 0 p.r) {u : Plane → ℝ} (hu : ContDiffAt ℝ 1 u x)
    {f : Fin 2 → E3} (hf : Orthonormal ℝ f) (ht : ∀ i, ⟪N (p.X x),f i⟫ = 0) :
    (∑ j, fderiv ℝ (svWeight p.X u (fun z => innerSL ℝ (p.X z)) j) x (b j)) =
      joArea p.X x * (⟪p.X x,svGrad p.X u x⟫ + u x *
        (2 - (∑ i, ⟪f i,svShape M N (p.X x) (f i)⟫) * ⟪p.X x,N (p.X x)⟫)) := by
  let I : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
  let B := fun z => I (p.X z)
  have h := ball_subset_closedBall hx
  have hc := p.hc x h
  have hB : ContDiffAt ℝ 1 B x := I.contDiff.contDiffAt.comp x (hc.of_le (by decide))
  have hdB (i) : I (fderiv ℝ p.X x (b i)) = fderiv ℝ B x (b i) := by
    have H := I.hasFDerivAt.comp x (hc.differentiableAt (by decide)).hasFDerivAt
    exact DFunLike.congr_fun H.fderiv.symm (b i)
  have htrace : (∑ i, I (f i) (f i)) = 2 := by
    change (∑ i, ⟪f i,f i⟫) = 2
    simp only [real_inner_self_eq_norm_sq,hf.1,one_pow,Fin.sum_univ_two,one_add_one_eq_two]
  have hi := (isOpen_ball.eventually_mem hx).mono fun y hy => p.hi y (ball_subset_closedBall hy)
  have htan := (isOpen_ball.eventually_mem hx).mono fun y hy i =>
    p.ht y (ball_subset_closedBall hy) (b i)
  have H := sv_div_point hc hi (p.hN x h) (p.hn x h) htan
    (fun i => sv_shape_chart p hx (b i)) hf ht hu hB hdB
  rw [htrace] at H
  exact H

end RemovableSingularityLean.RemovalCriteria
