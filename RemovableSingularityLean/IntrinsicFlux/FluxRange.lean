/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compact parameter range near a point distinct from the center

§5. Ambient distance keeps the initial time away from zero.
The upper bound for the shifted radius leaves a margin at the other
end of the common fan, including limits at the angular seam.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped ENNReal Real

local notation "E" => ENNReal.ofReal

theorem flux_range {S P : Set E3} {p x : E3} {d k : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hs : embedded_surface S) (hp : p ∈ S) (hne : x ≠ p) :
    ∀ᶠ y in 𝓝 x, fluxEnvelope S P d k y = fluxCost S d k p y →
      fluxRadius S P d k y ≤ 5 / 4 * d →
      ∀ T ∈ Ioo 0 (2 * d), ∀ θ ∈ Ioc (-π) π, intrinsicEDist S p y = E T →
        (T,θ) ∈ (Icc (dist p x / 2) (3 * d / 2)) ×ˢ (Icc (-π) π) := by
  have hx : 0 < dist p x := dist_pos.mpr hne.symm
  have hdist : ContinuousAt (fun y => dist p y) x := continuousAt_const.dist continuousAt_id
  filter_upwards [hdist.eventually (lt_mem_nhds (half_lt_self hx))] with y hy hmin hr T hT θ hθ he
  refine ⟨⟨?_,?_⟩,hθ.1.le,hθ.2⟩
  · have h := (edist_le_intrinsicEDist S p y).trans he.le
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff hT.1.le] at h
    exact hy.le.trans h
  have hoff : 0 ≤ k * cappedRadius S d p / 20 :=
    div_nonneg (mul_nonneg hk.le (cappedRadius_pos hs hd hp).le) (by norm_num)
  rw [fluxRadius,hmin,fluxCost,he,← ENNReal.ofReal_add hoff hT.1.le,
    ENNReal.toReal_ofReal (add_nonneg hoff hT.1.le)] at hr
  change T ≤ 3 * d / 2
  linarith only [hr,hoff,hd]

theorem flux_range_valid {d : ℝ} {p x : E3} {q : ℝ × ℝ} (hd : 0 < d) (hne : x ≠ p)
    (h : q ∈ (Icc (dist p x / 2) (3 * d / 2)) ×ˢ (Icc (-π) π)) :
    q.1 ∈ Ioo 0 (2 * d) :=
  ⟨(half_pos (dist_pos.mpr hne.symm)).trans_le h.1.1,h.1.2.trans_lt (by linarith only [hd])⟩

end RemovableSingularityLean.IntrinsicFlux
