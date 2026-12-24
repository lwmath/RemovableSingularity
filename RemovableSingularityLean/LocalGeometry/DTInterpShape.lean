/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphShape
public import RemovableSingularityLean.LocalGeometry.GraphBasis
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Dependence of the shape operator and second fundamental form on the jet

§2. Use the same horizontal coordinates and the upward
normal on both sheets. The shape endomorphism is the derivative
of the normal in the graph basis. Lower its index with the
induced metric to get the second fundamental form.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => Plane →L[ℝ] ℝ
local notation "Hess" => Plane →L[ℝ] (Plane →L[ℝ] ℝ)
local notation "D" => fderiv ℝ

local notation "Jet" => Dual × Hess

/-- Second fundamental form pulled back by the graph map, with A = dn. -/
@[expose] noncomputable def dtGraphForm (p : Dual) (H : Hess) : Hess :=
  (graphMetricForm p).comp (graphShape p H)

theorem dtGraphForm_apply (p : Dual) (H : Hess) (v w : Plane) :
    dtGraphForm p H v w = graphMetric p (graphShape p H v) w := rfl

/-- Uniform Lipschitz bound in operator norm for the shape endomorphism
and the covariant form in common graph coordinates. -/
theorem dt_interp_shape (M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j k : Jet, ‖j‖ ≤ M → ‖k‖ ≤ M →
      ‖graphShape j.1 j.2 - graphShape k.1 k.2‖ ≤ K * ‖j - k‖ ∧
      ‖dtGraphForm j.1 j.2 - dtGraphForm k.1 k.2‖ ≤ K * ‖j - k‖ := by
  let S := fun j : Jet => graphShape j.1 j.2
  let F := fun j : Jet => (S j, dtGraphForm j.1 j.2)
  have hc : ContDiff ℝ 1 S :=
    (((contDiff_graphNormalHorizontal (E := Plane)).fderiv_right (m := 1)
      (by simp)).comp contDiff_fst).clm_comp contDiff_snd
  have hf : ContDiff ℝ 1 F :=
    hc.prodMk (((contDiff_graphMetricForm (E := Plane)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp contDiff_fst |>.clm_comp hc)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Jet) M).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  have hp : 0 < max 1 K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 1 K, hp, ?_⟩
  intro j k hj hk
  have hmem {z : Jet} (hz : ‖z‖ ≤ M) : z ∈ closedBall (0 : Jet) M := by
    rw [mem_closedBall]
    exact (dist_zero_right z).trans_le hz
  have h := (convex_closedBall (0 : Jet) M).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable one_ne_zero z)
    (fun z hz => (hK z hz).trans (le_max_right 1 K))
    (hmem hk) (hmem hj)
  rw [Prod.norm_def] at h
  exact max_le_iff.mp h

end RemovableSingularityLean.LocalGeometry
