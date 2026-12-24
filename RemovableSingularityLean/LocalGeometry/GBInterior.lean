/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBCompare
public import RemovableSingularityLean.LocalGeometry.GBTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zygmund estimate with bounded frozen traces

On a disk of radius d the matrix at each center is held fixed as the
averaging scale runs from zero to d. At the displacement scale change
both neighboring kernels to the one at the midpoint.
-/

public section

namespace RemovableSingularityLean.LocalGeometry.GraphBound

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {K d ν M : ℝ}

theorem centered_estimate (hν : 0 < ν) (hK : 0 < K) (hd : 0 < d) (hM : 0 ≤ M)
    (i : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : E → ℝ) (a : E → Fin 3 → ℝ) (x h : E),
      ContDiff ℝ 2 w →
      (∀ y, dist x y ≤ d → ‖a y‖ ≤ K) →
      (∀ y, dist x y ≤ d → ‖a x - a y‖ ≤ K * dist x y) →
      (∀ y, dist x y ≤ d → ∀ v : E,
        ν * ‖v‖ ^ 2 ≤ ∑ j, ∑ k, coeff (a y) j k * v j * v k) →
      (∀ y, dist x y ≤ d → ∀ t : ℝ, 0 < t → t ≤ d →
        ∀ z : E, ‖z‖ ≤ 2 → |partialG w i (y + t • z)| ≤ K) →
      (∀ y, dist x y ≤ d → ∀ t : ℝ, 0 < t → t ≤ d →
        (∫ z in closedBall (0 : E) 2, |traceH (a y) w (y + t • z)|) ≤ M) →
      ‖h‖ ≤ d → |partialG w i (x+h) + partialG w i (x-h) - 2*partialG w i x| ≤ C * ‖h‖ := by
  obtain ⟨B,hB,hk⟩ := smooth_kernel_bounds (k := kernel ν) K (kernel_smooth ν)
  obtain ⟨J,hJ,hj⟩ := smooth_kernel_bounds (k := fun a => moment ν a i) K (moment_smooth ν i)
  obtain ⟨b,hb,hb'⟩ := kernel_mass_lower hν K
  let V := volume.real (closedBall (0 : E) 2)
  have hV : 0 ≤ V := measureReal_nonneg
  let L := J * M / ν ^ 2
  let P := L + B * K * (2*K * V)
  let N := B * (K * V)
  let C := (4*P+L+N/d)/b
  have hc : 0 ≤ C := by unfold C P L N; positivity
  refine ⟨C+1,by linarith,?_⟩
  intro w a x h hw ha hal he hg hm hh
  by_cases hh0 : h = 0
  · simp [hh0, two_mul]
  have hp := norm_pos_iff.mpr hh0
  have h0 : dist x x ≤ d := by simpa using hd.le
  let G := partialG w i
  have hcG := (partialG_cd hw i).continuous
  have hs (y) (hy : dist x y ≤ d) := kernel_support hν (quad_lower (he y hy))
  let F := fun y => avg (kernel ν (a x)) G y
  have small (y) (hy : dist x y ≤ ‖h‖) : |F y ‖h‖ - F y 0| ≤ P * ‖h‖ := by
    have hy' := hy.trans hh
    have h1 := small_scale (x := y) hw i hν (quad_lower (he y hy'))
      (det_lower hν (he y hy')) hp (B := J)
      (fun z hz => (hj _ (ha y hy') z hz).1)
      (fun t ht => hm y hy' t ht.1 (ht.2.le.trans hh))
    have h2 := avg_change hcG (kernel_cd ν _).continuous (kernel_cd ν _).continuous
      (hs x h0) (hs y hy') (B := B * (K * ‖h‖)) (fun z hz =>
        ((hk _ (ha x h0) z hz).2.1 _ (ha y hy')).trans
          (mul_le_mul_of_nonneg_left ((hal y hy').trans
            (mul_le_mul_of_nonneg_left hy hK.le)) hB.le))
      (hg y hy' _ hp hh)
    unfold F G P L V
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h1, abs_le.mp h2]
  have large := large_scale (x := x) hw i hν (quad_lower (he x h0))
    (det_lower hν (he x h0)) hp hh hJ.le hM
    (fun z hz => (hj _ (ha x h0) z hz).2.2)
    (fun t ht => hm x h0 t (hp.trans ht.1) ht.2.le)
  have hlast := avg_second (kernel_cd ν (a x)).continuous hcG (hs x h0) hd hh
    (B := B) (fun z hz => (hk _ (ha x h0) z hz).2.2) (int_size _ (hg x h0 d hd le_rfl))
  rw [mul_right_comm B] at hlast
  apply le_trans _ (mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith) hp.le)
  refine join_scales (P := F) (K := N) (B := L) hb hd hh small large ?_
    (by unfold N; positivity) ⟨_, hb' _ (ha x h0) (quad_lower (he x h0)),fun y => avg_zero _ _ y⟩
  exact hlast

end RemovableSingularityLean.LocalGeometry.GraphBound
