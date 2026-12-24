/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
public import RemovableSingularityLean.LocalGeometry.JOEstimates
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Common graph equation bounds at a curvature center

§4. The normalized graph uses normals of length
between one and two. For nearby pairs the whole segment stays in
the larger annulus. For distant pairs use just the two size bounds.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "W" => Set.prod K
  (closedBall (0 : E3) 2 ⊓ Set.ofPred (fun z : E3 => 1 ≤ ‖z‖))

local notation "A" => Set.prod K (Set.ofPred (fun n : E3 => ‖n‖ ∈ Icc (1 / 2 : ℝ) 2))

noncomputable local instance tubeCenterFormGroup : NormedAddCommGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance
noncomputable local instance tubeCenterFormSpace : NormedSpace ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance

private theorem tube_center_size {F : E3 → E3 → ℝ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hjet : tubeChordBounds F R) (z : E3 × E3) (hz : z ∈ A) :
    ‖joP F z‖ ≤ 48 * R ∧ ‖joH F z‖ ≤ 48 * R ∧
    DifferentiableAt ℝ (joP F) z ∧ DifferentiableAt ℝ (joH F) z ∧
    ‖D (joP F) z‖ ≤ 48 * R ∧ ‖D (joH F) z‖ ≤ 48 * R := by
  obtain ⟨x,n⟩ := z
  have hx : x ∈ B := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hz.1
  have hn : ‖n‖ ∈ Icc (1 / 2 : ℝ) 2 := hz.2
  have hg := hf x hx n (norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hn.1))
  obtain ⟨_,h₂,h₃⟩ := gap_derivative_bounds_of_homogeneous (G := Function.uncurry F)
    (L := R) isOpen_ball hx (fun y hy q t ht => by
      change F y (t • q) = t * F y q
      rw [hh y hy,abs_of_pos ht]) hf
    (fun q hq => hjet x hz.1 q (by rw [hq]; constructor <;> norm_num)) hn.1 hn.2
  have h := white_coefficients_smooth hg
  refine ⟨?_,?_,h.fst.differentiableAt one_ne_zero,h.snd.differentiableAt one_ne_zero,?_,?_⟩
  · refine le_trans (b := 16 * R) ?_ (by linarith)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    rw [Real.norm_eq_abs]
    exact joP_bound hg h₂ a b
  · rw [Real.norm_eq_abs]
    exact (joH_bound hg h₂).trans (by linarith)
  · refine le_trans (b := 16 * R) ?_ (by linarith)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    rw [Real.norm_eq_abs]
    exact joP_deriv_bound hg h₃ d a b
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => ?_
    rw [Real.norm_eq_abs]
    exact (joH_deriv_bound hg h₃ d).trans (by linarith)

private theorem tube_center_move {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E3 × E3 → Y} {R : ℝ} (hR : 0 < R)
    (hs : ∀ z ∈ A, ‖f z‖ ≤ R) (hd : ∀ z ∈ A, DifferentiableAt ℝ f z)
    (hb : ∀ z ∈ A, ‖D f z‖ ≤ R)
    {z w : E3 × E3} (hz : z ∈ W) (hw : w ∈ W) :
    ‖f z - f w‖ ≤ 4 * R * dist z w := by
  have hsub : W ⊆ A := fun _ h => ⟨h.1,(by norm_num : (1 / 2 : ℝ) ≤ 1).trans h.2.2,
    mem_closedBall_zero_iff.mp h.2.1⟩
  by_cases h : dist z w ≤ 1 / 2
  · have hm : segment ℝ z w ⊆ A := by
      intro p hp
      have hp' : dist p z ≤ 1 / 2 :=
        (convex_closedBall z (1 / 2)).segment_subset (mem_closedBall_self (by norm_num))
          (show w ∈ closedBall z (1 / 2) by rwa [mem_closedBall,dist_comm]) hp
      rw [Prod.dist_eq] at hp'
      have ht := (le_max_right _ _).trans hp'
      have hl := norm_sub_norm_le z.2 p.2
      rw [← dist_eq_norm,dist_comm] at hl
      obtain ⟨a,b,ha,hb',hab,rfl⟩ := hp
      exact ⟨(convex_closedBall _ _) hz.1 hw.1 ha hb' hab,
        by linarith only [ht,hl,show 1 ≤ ‖z.2‖ from hz.2.2],
        mem_closedBall_zero_iff.mp ((convex_closedBall _ _) hz.2.1 hw.2.1 ha hb' hab)⟩
    rw [dist_eq_norm]
    have hc : Convex ℝ (segment ℝ z w) := convex_segment _ _
    exact (hc.norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => hd p (hm hp)) (fun p hp => hb p (hm hp))
      (right_mem_segment ℝ z w) (left_mem_segment ℝ z w)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  exact (norm_sub_le _ _).trans ((add_le_add (hs z (hsub hz)) (hs w (hsub hw))).trans
    (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hR.le]))

theorem tube_center_bounds {F : E3 → E3 → ℝ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hjet : tubeChordBounds F R) :
    let M := max 1 (4 * (48 * R))
    (∀ z ∈ W, ‖D (D (F z.1)) z.2‖ ≤ M ∧ |mixedNormalTrace F z.1 z.2| ≤ M) ∧
    ∀ z ∈ W, ∀ w ∈ W,
      ‖D (D (F z.1)) z.2 - D (D (F w.1)) w.2‖ ≤ M * dist z w ∧
      |mixedNormalTrace F z.1 z.2 - mixedNormalTrace F w.1 w.2| ≤ M * dist z w := by
  intro M
  have h := tube_center_size hR hh hf hjet
  have hM : 4 * (48 * R) ≤ M := le_max_right _ _
  constructor
  · intro z hz
    have hu : z ∈ A := ⟨hz.1,(by norm_num : (1 / 2 : ℝ) ≤ 1).trans hz.2.2,
      mem_closedBall_zero_iff.mp hz.2.1⟩
    have hm : 48 * R ≤ M := le_trans (by linarith) hM
    exact ⟨(h z hu).1.trans hm, (Real.norm_eq_abs _).symm.trans_le ((h z hu).2.1.trans hm)⟩
  intro z hz w hw
  have hm := mul_le_mul_of_nonneg_right hM (dist_nonneg (x := z) (y := w))
  have h₀ : 0 < 48 * R := by positivity
  refine ⟨(tube_center_move (f := joP F) h₀ (fun p hp => (h p hp).1)
    (fun p hp => (h p hp).2.2.1) (fun p hp => (h p hp).2.2.2.2.1) hz hw).trans hm,?_⟩
  rw [← Real.norm_eq_abs]
  exact (tube_center_move (f := joH F) h₀ (fun p hp => (h p hp).2.1)
    (fun p hp => (h p hp).2.2.2.1) (fun p hp => (h p hp).2.2.2.2.2) hz hw).trans hm

end RemovableSingularityLean.OneSidedCurvature
