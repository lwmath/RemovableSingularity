/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxMinSegment
public import RemovableSingularityLean.IntrinsicFlux.FluxArcNormal
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Comparing nearby normals

§5. Every point on the minimizing segment stays in
the intrinsic ball carrying the curvature and normal assumptions.
The derivative of the normal along the unit geodesic is bounded
by the curvature there.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria

local notation "E" => ENNReal.ofReal

theorem flux_near_normal {S : Set E3} {p q : E3} {R t C : ℝ} (hs : embedded_surface S)
    (hp : p ∈ S) (hq : q ∈ S) (hc : 0 ≤ C) (ht : 0 ≤ t) (hlt : t < R)
    (he : intrinsicEDist S p q = E t)
    (hk : IsCompact (closure {y ∈ S | intrinsicEDist S p y < E R}))
    (hks : closure {y ∈ S | intrinsicEDist S p y < E R} ⊆ S ∩ closedBall (0 : E3) (1/2))
    (hA : ∀ y ∈ S, intrinsicEDist S p y ≤ E R → gapBaseCurvature S y ≤ C)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2),
      ContinuousWithinAt ν S x ∧ ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) :
    ‖ν p - ν q‖ ≤ C*t := by
  obtain ⟨γ,V,h0,hend,hu⟩ := flux_min_segment hs hp hq ht hlt he hk (hks.trans inter_subset_left)
  have hd (s) (h : s ∈ Icc 0 t) :
      DifferentiableAt ℝ (ν ∘ γ) s ∧ ‖deriv (ν ∘ γ) s‖ ≤ C := by
    obtain ⟨hm,hdist,hnear⟩ := hu s h
    have hb : intrinsicEDist S p (γ s) < E R :=
      hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h.1).mpr (h.2.trans_lt hlt))
    obtain ⟨hn,hbnd⟩ := flux_arc_normal hs hm.2.2.1 hnear
      (hν _ (hks (subset_closure ⟨hm.1,hb⟩)))
    refine ⟨hn.differentiableAt,?_⟩
    rw [hn.deriv]
    rw [hm.2.1,mul_one] at hbnd
    exact hbnd.trans (hA _ hm.1 hb.le)
  have h := (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le
    (fun s h => (hd s h).1) (fun s h => (hd s h).2)
    (right_mem_Icc.mpr ht) (left_mem_Icc.mpr ht)
  rw [Function.comp_apply,Function.comp_apply,h0,hend] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by rw [zero_sub,norm_neg,Real.norm_eq_abs,
    abs_of_nonneg ht]) hc)

end RemovableSingularityLean.IntrinsicFlux
