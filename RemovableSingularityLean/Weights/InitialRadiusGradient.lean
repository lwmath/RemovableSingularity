/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialTangential
public import RemovableSingularityLean.Weights.InitialRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scaled derivative of the relative curvature radius

§6. Multiplication by the radius at the base point
controls the denominator in the difference quotient. The variable
cap bounds the error from differentiating that denominator.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature FiniteGenus
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem initial_radius_change {S : Set E3} {x y : E3} {t : ℝ} (hp : proper_in S P₀)
    (hx : x ∈ S) (hy : y ∈ S) (ht : 0 ≤ t)
    (hd : intrinsicEDist S x y ≤ E (3 / 2 * t)) :
    ‖relativeCurvatureRadius S y - relativeCurvatureRadius S x‖ ≤ 2 / ‖x‖ * t := by
  let d := relativeCurvatureRadius S
  let c := fun z => cappedRadius S (‖z‖ / 100) z
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (hp.1 hx).2
  have hn' : 0 < ‖y‖ := norm_pos_iff.mpr (hp.1 hy).2
  have hc : |c y - c x| ≤ 3 / 2 * t := by
    have H := (initial_radius_lipschitz hp hx hy).trans hd
    rw [edist_comm,edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff (by positivity)] at H
    exact H
  have hr : |‖x‖ - ‖y‖| ≤ 3 / 2 * t := by
    have H := (edist_le_intrinsicEDist S x y).trans hd
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (by positivity),dist_eq_norm] at H
    exact (abs_norm_sub_norm_le x y).trans H
  have hb : |d y| ≤ 1 / 100 := by
    have hn0 : 0 ≤ d y := div_nonneg ENNReal.toReal_nonneg hn'.le
    rw [abs_of_nonneg hn0]
    apply (div_le_iff₀ hn').mpr
    rw [one_div, inv_mul_eq_div]
    exact cappedRadius_le_cap (by positivity) S y
  have he (z : E3) (hz : 0 < ‖z‖) : d z * ‖z‖ = c z := div_mul_cancel₀ _ hz.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ hn, Real.norm_eq_abs]
  rw [← abs_of_pos hn, ← abs_mul,
    show (d y - d x) * ‖x‖ = (c y - c x) + d y * (‖x‖ - ‖y‖) by
      rw [← he x hn,← he y hn'];ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [hc,ht,mul_le_mul hb hr (abs_nonneg _) (by norm_num)]

theorem initial_radius_gradient {S : Set E3} {x : E3}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hx : x ∈ S) :
    ‖‖x‖ • gapBaseGradient S (relativeCurvatureRadius S) x‖ ≤ 2 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (hp.1 hx).2
  rw [norm_smul,Real.norm_of_nonneg hn.le,mul_comm,← le_div_iff₀ hn]
  refine initial_tangential hs hx (by positivity) ?_
  intro n φ hφ
  obtain ⟨r,hr,h⟩ := initial_lift hφ
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [ball_mem_nhds (0:Plane) hr,hφ.2.2.2.1] with u hu hm
  have hd := h 0 (mem_ball_self hr) u hu
  rw [hφ.2.1, dist_zero_left] at hd
  rw [Function.comp_apply,Function.comp_apply,hφ.2.1,sub_zero]
  exact initial_radius_change hp hx hm (norm_nonneg _) hd

end RemovableSingularityLean.Weights
