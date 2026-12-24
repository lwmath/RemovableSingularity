/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCircle
public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation

/-!
# Corner jumps of the comparison circle

At a corner the base point and the unit normal agree. The cross
product with that normal does not increase the change of direction.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open OneSidedCurvature
open scoped Real

local notation "E" => ENNReal.ofReal

theorem flux_circle_corner {r : ℝ} (hr : 0 < r) (t : ℝ) (x n e v : E3) (hn : ‖n‖ = 1) :
    E ‖fluxCircle r t x v (tubeCross n v) - fluxCircle r t x e (tubeCross n e)‖ ≤
      E (3*r) * E ‖e-v‖ := by
  have hc : ‖tubeCross n (e-v)‖ ≤ ‖e-v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [tubeCross_norm_sq,hn,one_pow,one_mul]
    exact sub_le_self _ (sq_nonneg _)
  have heq : tubeCross n e - tubeCross n v = tubeCross n (e-v) :=
    (map_sub (tubeCrossL n) e v).symm
  have hr' : 0 ≤ 3*r := mul_nonneg (by norm_num) hr.le
  rw [norm_sub_rev,← ENNReal.ofReal_mul hr']
  apply ENNReal.ofReal_le_ofReal
  unfold fluxCircle
  rw [add_sub_add_left_eq_sub,← smul_sub,add_sub_add_comm,← smul_sub,← smul_sub,heq]
  simpa only [max_eq_left hc] using flux_circle_norm hr t (e-v) (tubeCross n (e-v))

theorem flux_circle_return (x e v : E3) {r : ℝ} (hr : 0 < r) :
    fluxCircle r (2*π*r) x e v = x := by
  simp [fluxCircle,mul_div_cancel_right₀ _ hr.ne']

end RemovableSingularityLean.IntrinsicFlux
