/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartDilation
import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite area on an open dilated annulus

§7. The closed annulus still misses the puncture and
the outer sphere. Properness on the original surface therefore
gives a compact set of finite area containing the dilated image.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric LocalGeometry RemovalCriteria MeasureTheory
open scoped ENNReal

theorem band_moment_derivative_physical_area {S : Set E3} {R : ℝ}
    (hs : embedded_surface S) (hp : proper_in S (ball (0:E3) 1 \ {(0:E3)}))
    (hR : R ∈ Ioc (0:ℝ) 1) :
    let T := {y : E3 | R • y ∈ S} ∩ {y | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    T ⊆ closedBall (0:E3) 1 ∧ surfaceMeasure E3 T < ⊤ := by
  intro T
  have hpos := hR.1
  let K := closedBall (0:E3) (R/4) \ ball (0:E3) (R/64)
  have hk : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hku : K ⊆ ball (0:E3) 1 \ {(0:E3)} := by
    intro x hx
    refine ⟨closedBall_subset_ball (by linarith only [hR.2]) hx.1,?_⟩
    rintro (rfl : x = 0)
    exact hx.2 (mem_ball_self (by positivity))
  have hi : surfaceMeasure E3 (S ∩ K) < ⊤ := by
    refine finite_area_of_compact_c1 ?_ (hp.isCompact_inter hk hku) inter_subset_left
    intro x hx
    obtain ⟨g,hg⟩ := hs x hx
    exact ⟨g,hg.1.of_le (by norm_num),hg.2⟩
  have him : (fun y : E3 => (0:E3) + R • y) '' T ⊆ S ∩ K := by
    rintro _ ⟨y,hy,rfl⟩
    simp only [zero_add]
    refine ⟨hy.1,?_,?_⟩
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hpos.le]
      linarith only [mul_le_mul_of_nonneg_left hy.2.2.le hpos.le]
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hpos.le]
    linarith only [mul_le_mul_of_nonneg_left hy.2.1.le hpos.le]
  have h := (measure_mono him).trans_lt hi
  rw [surfaceMeasure_chart_dilation 0 hpos] at h
  refine ⟨fun _ hy => mem_closedBall_zero_iff.mpr (hy.2.2.le.trans (by norm_num)),?_⟩
  by_contra! htop
  rw [top_le_iff.mp htop,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hpos))] at h
  exact lt_irrefl _ h

end RemovableSingularityLean.Weights
