/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightLip
public import RemovableSingularityLean.OneSidedCurvature.HigherWedge
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Weak curl of a Lipschitz multiple of a gradient

§7. The logarithm of a height is C¹ on the chosen chart.
The coefficient has corners. Use its weak first derivative and the
exterior product rule, without differentiating the height twice.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry
open scoped ENNReal NNReal ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0:Plane)
local notation "K" => closedBall (0:Plane)
local notation "D" => fderiv ℝ

variable {r R : ℝ} {f g : Plane → ℝ} {C : ℝ≥0}

@[expose] noncomputable def bandCurlWedge (f g : Plane → ℝ) (x : Plane) : ℝ :=
  D f x (b 0) * D g x (b 1) - D f x (b 1) * D g x (b 0)

private theorem band_curl_lip (hf : LipschitzOnWith C f (K R))
    (hd : ∀ᵐ x ∂volume.restrict (B R), DifferentiableAt ℝ f x) (v : Plane) :
    nhWeakDisk R 4 v f (fun x => D f x v) := by
  have hw : nhWeakDisk R 4 v (fun _ => 1) (fun _ => 0) := by
    simpa using nh_weak_disk_classical (r := R) (f := fun _ => 1) v 4
      (fun _ _ => contDiffAt_const)
  simpa using band_height_lip_mul (by norm_num : (1:ℝ≥0∞) ≤ 4) hw hf hd

theorem band_curl_wedge (hr : 0 < r) (hrR : r < R)
    (hf : LipschitzOnWith C f (K R))
    (hd : ∀ᵐ x ∂volume.restrict (B R), DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ K R, ContDiffAt ℝ 1 g x) :
    IntegrableOn (bandCurlWedge f g) (B r) ∧
    ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
    let z := fun x => φ x * bandCurlWedge f g x + f x * bandCurlWedge φ g x
    IntegrableOn z (B r) ∧ (∫ x in B r, z x) = 0 := by
  let F := fun i x => D f x (b i)
  let G := fun i x => D g x (b i)
  have hF (i) : nhWeakDisk R 4 (b i) f (F i) := band_curl_lip hf hd _
  have hG (i) : nhWeakDisk R 4 (b i) g (G i) := nh_weak_disk_classical _ 4 hg
  have hc := hf.continuousOn
  have hg' := (hG 0).1
  have hsub : B r ⊆ B R := ball_subset_ball hrR.le
  have hcl : K r ⊆ K R := closedBall_subset_closedBall hrR.le
  have hl {u : Plane → ℝ} (hu : MemLp u 4 (volume.restrict (B R))) :
      MemLp u 2 (volume.restrict (B r)) := by
    have : IsFiniteMeasure (volume.restrict (B r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact (hu.mono_measure (Measure.restrict_mono_set _ hsub)).mono_exponent (by norm_num)
  have hi (i j) : IntegrableOn (fun x => F i x * G j x) (B r) :=
    (hl (hF i).2.1).integrable_mul (hl (hG j).2.1)
  have hI : IntegrableOn (bandCurlWedge f g) (B r) := (hi 0 1).sub (hi 1 0)
  refine ⟨hI,?_⟩
  intro φ hφ hk ht z
  have h₁ : IntegrableOn (fun x => φ x * bandCurlWedge f g x) (B r) :=
    IntegrableOn.continuousOn_mul_of_subset hφ.continuous.continuousOn hI
      (isCompact_closedBall _ _) measurableSet_ball ball_subset_closedBall
  have h₂ : IntegrableOn (fun x => f x * bandCurlWedge φ g x) (B r) := by
    have hgc (i) : ContinuousOn (G i) (K r) := fun x hx =>
      (((hg x (hcl hx)).fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
    have hφc (i) : ContinuousOn (fun x => D φ x (b i)) (K r) :=
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    have h' := (hc.mono hcl).mul (((hφc 0).mul (hgc 1)).sub ((hφc 1).mul (hgc 0)))
    exact (h'.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine ⟨h₁.add h₂,?_⟩
  unfold z
  rw [integral_add h₁ h₂]
  apply eq_neg_iff_add_eq_zero.mp
  refine weak_wedge_product (F := F) (G := G) hr hrR
    (hc.mono ball_subset_closedBall) (hg'.mono ball_subset_closedBall)
    (fun i => (hF i).2.1) (fun i => (hG i).2.1) ?_ ?_ hφ hk ht
  · intro i ψ hψ hsup hsub
    simpa only [mul_comm] using (hF i).2.2 ψ hψ hsup hsub
  intro i ψ hψ hsup hsub
  simpa only [mul_comm] using (hG i).2.2 ψ hψ hsup hsub

end RemovableSingularityLean.Weights
