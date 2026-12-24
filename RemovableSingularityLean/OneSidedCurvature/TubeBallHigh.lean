/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRayDefect
public import RemovableSingularityLean.OneSidedCurvature.MassCenter
public import RemovableSingularityLean.LocalGeometry.JOBase
public import RemovableSingularityLean.OneSidedCurvature.TubeCenterCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A ball of uniformly positive rescaled defect

§4. When the capped radius is small, choose a point
of curvature Q above the reciprocal scale in the half-radius ball.
Stationarity controls the curvature from below on a disk of radius
c/Q. The bounded reference shape then leaves a uniform lower bound
for the rescaled defect on that disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "B" => ball (0 : E3) 1

theorem tube_ball_high {L l : ℝ} (hl : 0 < l)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ b : ℝ, 0 < b ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ} {t : ℝ},
      let D := tubeDefect S (leafNormal (graphHeight e w)) (tubeReference e w)
      IsOpen U → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → proper_in S U → stationary F S U → x ∈ S →
      closedBall x t ⊆ U → closedBall x t ⊆ ball 0 (1 / 4) →
      t ∈ Ioc (0 : ℝ) (1 / 8) → 6 * L ^ 2 * t ^ 2 ≤ 1 / 8 →
      cappedRadius S t x < t / 2 →
      ∃ p ∈ S, ∃ r ∈ Ioc (0 : ℝ) 1, ∀ y ∈ S, intrinsicEDist S p y < E r →
        intrinsicEDist S x y < E t ∧ r * gapBaseCurvature S y ≤ 1 ∧
          b ≤ r ^ 2 * D y ^ 2 := by
  obtain ⟨c,hc,hc',hcore⟩ := tube_center_core hl hJ₀
  refine ⟨c ^ 2 / 16,by positivity,?_⟩
  intro F hb hh hf hell hjoint
    S U e x w t D ho he hw hd hm hs hp hstat hx hu hball ht hsmall hrad
  have ht' := ht.1
  have hhalf := half_le_self ht'.le
  obtain ⟨p,hpS,hxp,hQ',hupper⟩ := mass_curvature_center hs hp hx
    ((closedBall_subset_closedBall hhalf).trans hu) (half_pos ht') hhalf
    (by linarith only [ht.2]) hrad
  let Q := gapBaseCurvature S p
  have hQt : 1 / t < Q := by
    rw [show 2 * (t / 2) = t by ring] at hQ'
    exact hQ'
  have hQ : 4 < Q := lt_trans (by rw [lt_div_iff₀ ht']; linarith only [ht.2]) hQt
  have hq : 0 < Q := by linarith only [hQ]
  have hinv : 1 / Q ≤ t := (div_le_iff₀' hq).mpr ((div_lt_iff₀ ht').mp hQt).le
  have h₀ : 1 / (8 * Q) < t / 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 8 * Q)]
    linarith only [(div_lt_iff₀ ht').mp hQt]
  have hxy {y : E3} (hy : intrinsicEDist S p y ≤ E (1 / (8 * Q))) :
      intrinsicEDist S x y < E t := by
    have h := (intrinsicEDist_triangle S x p y).trans_lt
      (ENNReal.add_lt_add hxp (hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (half_pos ht')).mpr h₀)))
    rwa [← ENNReal.ofReal_add (half_pos ht').le (half_pos ht').le,add_halves] at h
  have hnear {y : E3} (hy : intrinsicEDist S x y < E t) : y ∈ closedBall x t := by
    have h := (edist_le_intrinsicEDist S x y).trans_lt hy
    rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff ht'] at h
    exact mem_closedBall.mpr ((dist_comm y x).trans_le h.le)
  have hpn : ‖p‖ < 1 / 4 := mem_ball_zero_iff.mp
    (hball (hnear (hxp.trans_le (ENNReal.ofReal_le_ofReal hhalf))))
  have hcompact := hp.isCompact_inter (isCompact_closedBall x t) hu
  have hlow := hcore hb hh hf hell hjoint hs (massStationary.of_open ho hp.1 hstat) hpS hpn hQ
    hcompact inter_subset_left (fun y hy hy' => ⟨⟨hy,hnear (hxy hy')⟩,hupper y hy hy'⟩)
  let r := c / Q
  have hr : 0 < r := div_pos hc hq
  have hrQ : r * Q = c := div_mul_cancel₀ _ hq.ne'
  have hr' : r ≤ 1 / (8 * Q) := calc
    r ≤ (1 / 8) / Q := div_le_div_of_nonneg_right hc' hq.le
    _ = 1 / (8 * Q) := by ring
  refine ⟨p,hpS,r,⟨hr,by linarith only [hr',h₀,ht.2]⟩,?_⟩
  intro y hy hy'
  have h₁ := hy'.le.trans (ENNReal.ofReal_le_ofReal hr')
  refine ⟨hxy h₁,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left (hupper y hy h₁) hr.le
    change r * gapBaseCurvature S y ≤ r * (2 * Q) at h
    linarith only [h,hrQ,hc']
  have hlower : c / 2 ≤ r * gapBaseCurvature S y := by
    have h := mul_le_mul_of_nonneg_left (hlow y hy hy'.le) hr.le
    change r * (Q / 2) ≤ _ at h
    linarith only [h,hrQ]
  have hbound : gapBaseCurvature S y ^ 2 ≤ 2 * D y ^ 2 + 6 * L ^ 2 :=
    tube_ray_defect_graph he hw hd hm (hp.1 hy)
  have hrt : r ≤ c * t := by
    have h := mul_le_mul_of_nonneg_left hinv hc.le
    rw [← mul_div_assoc,mul_one] at h
    exact h
  have herror : 6 * L ^ 2 * r ^ 2 ≤ c ^ 2 / 8 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrt 2)
      (by positivity : 0 ≤ 6 * L ^ 2)
    linarith only [h,mul_le_mul_of_nonneg_left hsmall (sq_nonneg c)]
  linarith only [herror,pow_le_pow_left₀ (half_pos hc).le hlower 2,
    mul_le_mul_of_nonneg_left hbound (sq_nonneg r)]

end RemovableSingularityLean.OneSidedCurvature
