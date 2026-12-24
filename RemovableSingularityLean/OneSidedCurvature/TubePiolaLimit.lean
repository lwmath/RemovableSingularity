/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubePiola
import RemovableSingularityLean.OneSidedCurvature.TubeDivMoll
import RemovableSingularityLean.OneSidedCurvature.HigherMultiplier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Signed pullback of a continuous reference flux

§4. Smooth the planar flux and its distributional
divergence on a smaller base disk. Pull back by an arbitrary C²
horizontal map. The cofactor formula survives the limit even at a
critical point and needs no inverse for the horizontal map.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter Topology
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "K" => closedBall (0 : Plane)
local notation "B" => ball (0 : Plane)

theorem tube_piola_weak {r s R : ℝ} {P : Plane → Plane} {z : Fin 2 → Plane → ℝ}
    {g u : Plane → ℝ} (hs : 0 < s) (hsR : s < R)
    (hz : ∀ i, ContinuousOn (z i) (B R)) (hg : ContinuousOn g (B R))
    (h : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B R →
      (∫ y in B R, ∑ i, D φ y (e i) * z i y) = ∫ y in B R, φ y * g y)
    (hP : ∀ x ∈ K r, ContDiffAt ℝ 2 P x) (hmap : MapsTo P (K r) (K s))
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (ht : tsupport u ⊆ B r) :
    (∫ x in B r, ∑ i, D u x (e i) * tubeAdj P x (fun j => z j (P x)) i) =
      ∫ x in B r, u x * tubeDet P x * g (P x) := by
  obtain ⟨Z,hZ,hzlim,hglim⟩ := tube_div_moll hs hsR hz hg h
  have hp (x) (hx : x ∈ K r) := (hP x hx).of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  have hc : ContinuousOn P (K r) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
  have hm : MapsTo P (K r) (B R) := hmap.mono_right (closedBall_subset_ball hsR)
  let a := fun j x => ∑ i, D u x (e i) * tubeAdj P x (fun k => if k = j then 1 else 0) i
  have ha (j : Fin 2) : ContinuousOn (a j) (K r) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hd := (hu.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := e i))
    exact hd.continuousOn.mul (tube_adj_continuous (z := fun k _ => if k = j then 1 else 0)
      hp (fun _ => continuousOn_const) i)
  have hi {v : Plane → ℝ} (hv : ContinuousOn v (K r)) : IntegrableOn v (B r) :=
    (hv.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  let L := fun w : Fin 2 → Plane → ℝ =>
    ∫ x in B r, ∑ i, D u x (e i) * tubeAdj P x (fun j => w j (P x)) i
  have he (w : Fin 2 → Plane → ℝ) (hw : ∀ i, ContinuousOn (w i ∘ P) (K r)) :
      L w = ∑ j, ∫ x in B r, w j (P x) * a j x := by
    have hwj (j) : IntegrableOn (fun x => w j (P x) * a j x) (B r) := hi ((hw j).mul (ha j))
    rw [← integral_finsetSum _ (fun j _ => hwj j)]
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    simp [a,Fin.sum_univ_two,tubeAdj]
    ring
  have hcZ (n j) : ContinuousOn (Z n j ∘ P) (K r) :=
    (hZ n j).continuous.comp_continuousOn hc
  have hcz (j) : ContinuousOn (z j ∘ P) (K r) := (hz j).comp hc hm
  have hleft : Tendsto (fun n => L (Z n)) atTop (𝓝 (L z)) := by
    simp only [fun n => he (Z n) (hcZ n),he z hcz]
    refine tendsto_finsetSum _ fun j _ => ?_
    exact higher_multiplier_uniform (fun n => hcZ n j) (hcz j)
      (((hzlim j).comp P).mono hmap) (hi (ha j))
  let G := fun n x => -(∑ i, D (Z n i) (P x) (e i))
  have hG (n) : ContinuousOn (G n) (K r) := by
    refine (continuousOn_finsetSum _ (fun i _ => ?_)).neg
    exact (((hZ n i).continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := e i))).comp_continuousOn hc
  have hright := higher_multiplier_uniform hG (hg.comp hc hm) ((hglim.comp P).mono hmap)
    (hi (hu.continuous.continuousOn.mul (tube_det_continuous hp)))
  rw [show (fun x => u x * tubeDet P x * g (P x)) =
    (fun x => (g ∘ P) x * (u x * tubeDet P x)) from funext fun _ => mul_comm _ _]
  refine tendsto_nhds_unique hleft (hright.congr (fun n => ?_))
  unfold L
  rw [tube_piola_smooth hP (fun i _ _ => (hZ n i).contDiffAt) hu hk ht, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_ball fun x _ => by simp only [G,Pi.mul_apply]; ring

end RemovableSingularityLean.OneSidedCurvature
