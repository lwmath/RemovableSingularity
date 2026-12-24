/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherSpinBound
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Local integrability of the lifted logarithmic gradient and angular flux

§4. The projected frame has bounded coefficients on any
smaller closed disk. This preserves square integrability of the lifted
fields and integrability of the signed divergence density.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry Matrix
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Vec" => Fin 2 → ℝ
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)
local notation "J" => (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)

variable {r R : ℝ} {a b : Plane → ℝ} {da db θ : Plane → Vec} {g : Plane → ℝ}
    {E : Fin 2 → Plane → E3}

private theorem higher_projected_lp {v : Plane → Fin 2 → Plane} {Z : Plane → Vec}
    (hv : ∀ i j, ContinuousOn (fun y => v y i j) (K r))
    (hz : ∀ i, MemLp (fun y => Z y i) 2 (μ r)) (i : Fin 2) :
    MemLp (fun y => higherComponents (v y) (Z y) i) 2 (μ r) := by
  simp only [higherComponents, EuclideanSpace.basisFun_repr, Fin.sum_univ_two]
  exact ((jo_disk_memLp (hv i 0) ∞).mul (hz 0)).add ((jo_disk_memLp (hv i 1) ∞).mul (hz 1))

private theorem higher_log_lp (ha : ContinuousOn a (K r)) (hb : ContinuousOn b (K r))
    (hda : ∀ i, MemLp (fun y => da y i) 2 (μ r))
    (hdb : ∀ i, MemLp (fun y => db y i) 2 (μ r)) :
    let V := fun y => Real.sqrt (1 + a y ^ 2 + b y ^ 2)
    ∀ i, MemLp (fun y => higherLog (a y) (b y) (V y) (da y) (db y) i) 2 (μ r) := by
  intro V i
  have hc : ContinuousOn V (K r) :=
    ((continuousOn_const.add (ha.pow 2)).add (hb.pow 2)).sqrt
  have hn (y) (_ : y ∈ K r) : V y ^ 2 ≠ 0 := by unfold V; positivity
  have hu : MemLp (fun y => a y * da y i + b y * db y i) 2 (μ r) :=
    ((jo_disk_memLp ha ∞).mul (hda i)).add ((jo_disk_memLp hb ∞).mul (hdb i))
  exact (jo_disk_memLp ((hc.pow 2).inv₀ hn) ∞).mul hu

/-- The two ambient vectors and the signed density formed from the
same planar representatives as in the weak angular identity. -/
theorem higher_lift_lp (hrR : r < R) (Q : E3 →L[ℝ] Plane)
    (ha : ContinuousOn a (B R)) (hb : ContinuousOn b (B R))
    (hda : ∀ i, MemLp (fun y => da y i) 4 (μ R))
    (hdb : ∀ i, MemLp (fun y => db y i) 4 (μ R))
    (hθ : ∀ i, MemLp (fun y => θ y i) 4 (μ r))
    (hg : IntegrableOn g (B r)) (he : ∀ i, ContinuousOn (E i) (B R)) :
    let V := fun y => Real.sqrt (1 + a y ^ 2 + b y ^ 2)
    let Z := fun y => higherLog (a y) (b y) (V y) (da y) (db y)
    let Δ := fun y => higherFrameDet (fun i => Q (E i y))
    MemLp (fun y => higherLift Q E y (Z y)) 2 (μ r) ∧
      MemLp (fun y => higherTurn Q E y (θ y)) 2 (μ r) ∧
      IntegrableOn (fun y => -(Δ y * g y)) (B r) := by
  intro V Z Δ
  let v := fun y i => Q (E i y)
  have hsub : K r ⊆ B R := closedBall_subset_ball hrR
  have hμ : μ r ≤ μ R := Measure.restrict_mono_set _ (ball_subset_ball hrR.le)
  have : IsFiniteMeasure (μ r) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hz : ∀ i, MemLp (fun y => Z y i) 2 (μ r) :=
    higher_log_lp (da := da) (db := db) (ha.mono hsub) (hb.mono hsub)
      (fun i => ((hda i).mono_measure hμ).mono_exponent (by norm_num))
      (fun i => ((hdb i).mono_measure hμ).mono_exponent (by norm_num))
  have hE (i) := (he i).mono hsub
  have hv (i j) : ContinuousOn (fun y => v y i j) (K r) :=
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
      (Q.continuous.comp_continuousOn (hE i))
  have hΔ : ContinuousOn Δ (K r) :=
    ((hv 0 0).mul (hv 1 1)).sub ((hv 0 1).mul (hv 1 0))
  have hZ := higher_projected_lp (v := v) (Z := Z) hv hz
  have hT := higher_projected_lp (v := v) (Z := θ) hv
    (fun i => (hθ i).mono_exponent (by norm_num))
  have hm (i) := jo_disk_memLp (hE i) ∞
  refine ⟨?_, ?_, (hg.integrable.mul_of_top_right (jo_disk_memLp hΔ ∞)).neg⟩
  · simp only [higherLift, higherAmbient, Fin.sum_univ_two]
    exact ((hZ 0).smul (hm 0)).add ((hZ 1).smul (hm 1))
  · have h₀ (u : Vec) : (J *ᵥ u) 0 = -u 1 := by simp [mulVec, dotProduct, Fin.sum_univ_two]
    have h₁ (u : Vec) : (J *ᵥ u) 1 = u 0 := by simp [mulVec, dotProduct, Fin.sum_univ_two]
    simp only [higherTurn, higherAmbient, Fin.sum_univ_two, h₀, h₁]
    exact ((hT 1).neg.smul (hm 0)).add ((hT 0).smul (hm 1))

end RemovableSingularityLean.OneSidedCurvature
