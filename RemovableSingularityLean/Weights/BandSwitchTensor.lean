/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartBounds
public import RemovableSingularityLean.LocalGeometry.JOBase
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.JOEstimates

/-!
# Ellipticity of the switch tensor

§6. The vertical Hessian vanishes in the radial direction,
so its quadratic form on a vector agrees with the form on the component
perpendicular to the normal.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Bundle Manifold LocalGeometry
open scoped RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_switch_tensor (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0 : E3) 1 ⊆ φ.target) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ closedBall (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 →
      ∀ v : E3, 0 ≤ joP F (x,n) v v ∧ joP F (x,n) v v ≤ L * ‖v‖ ^ 2 := by
  intro F
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hi := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨m,L,hm,hL,hb⟩ := chartIntegrand_bounds hc hi hG (isCompact_closedBall _ _) htarget
  refine ⟨L,hL,?_⟩
  intro x hx n hn v
  obtain ⟨_,⟨_,h₂,_⟩,hell⟩ := hb x hx n hn
  have hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n) :=
    contDiffAt_chartIntegrand hc hi hG (htarget hx) (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z :=
    chartIntegrand_smul φ hG x
  constructor
  · let w := v - ⟪n,v⟫ • n
    have hw : ⟪n,w⟫ = 0 := by
      unfold w
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
        one_pow, mul_one, sub_self]
    have heq : joP F (x,n) w w = joP F (x,n) v v := by
      calc
        _ = joP F (x,n) w v := by
          change joP F (x,n) w (v - ⟪n,v⟫ • n) = _
          rw [map_sub, map_smul, (joP_radial hg hh w).2, smul_zero, sub_zero]
        _ = _ := by
          unfold w
          rw [map_sub, map_smul, sub_apply, smul_apply,
            (joP_radial hg hh v).1, smul_zero, sub_zero]
    rw [← heq]
    refine (mul_nonneg hm.le (sq_nonneg ‖w‖)).trans ((hell w hw).trans_eq ?_)
    exact (chart_vertical_hessian (hg.of_le (by decide)) w w).symm
  rw [sq, ← mul_assoc]
  exact (le_abs_self _).trans (joP_bound hg h₂ v v)

end RemovableSingularityLean.Weights
