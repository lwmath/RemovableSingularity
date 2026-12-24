/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCenters
public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
import RemovableSingularityLean.LocalGeometry.MinDistanceSubpath
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuity along the radial strip

§5. Unit speed controls the intrinsic distance along each ray,
even after it ceases to minimize. The radius is thus continuous on the
entire half-open time interval.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry OneSidedCurvature

theorem flux_strip {S P V : Set E3} {p : E3} {d k δ : ℝ} {A : ℝ × ℝ → E3 × E3}
    (hd : 0 < d) (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2 * d)))
    (h0 : ∀ θ : ℝ, (A (0, θ)).1 = p) (hv : closedBall p (2 * d) ⊆ V)
    (hr : ∀ x ∈ S ∩ V, ∀ y ∈ S ∩ V,
      edist (fluxRadius S P d k x) (fluxRadius S P d k y) ≤ intrinsicEDist S x y) :
    ∀ θ : ℝ, let γ := fun t => (A (t, θ)).1
      MapsTo γ (Ico 0 (2 * d)) (S ∩ V) ∧ ContinuousOn γ (Ico 0 (2 * d)) ∧
        ContinuousOn (fun t => fluxRadius S P d k (γ t)) (Ico 0 (2 * d)) := by
  intro θ γ
  have hu (t : ℝ) (ht : t ∈ Ico 0 (2 * d)) :
      MassUnitAt S γ (fun s => (A (s, θ)).2) t :=
    (hA t ⟨(neg_lt_zero.mpr hδ).trans_le ht.1, ht.2⟩ θ).1
  have hl : LipschitzOnWith 1 γ (Ico 0 (2 * d)) := by
    refine (convex_Ico 0 (2 * d)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun s => (A (s, θ)).2) (fun _ ht => (hu _ ht).2.2.1.hasDerivWithinAt) ?_
    intro t ht
    change ‖(A (t, θ)).2‖ ≤ 1
    exact (hu t ht).2.1.le
  have hm : MapsTo γ (Ico 0 (2 * d)) (S ∩ V) := by
    intro t ht
    refine ⟨(hu _ ht).1, hv (mem_closedBall.mpr ?_)⟩
    have hc := hl.dist_le_mul t ht 0 ⟨le_rfl, mul_pos zero_lt_two hd⟩
    rw [show γ 0 = p from h0 θ, NNReal.coe_one, one_mul, Real.dist_eq, sub_zero,
      abs_of_nonneg ht.1] at hc
    exact hc.trans ht.2.le
  have hdist (s t : ℝ) (hs : s ∈ Ico 0 (2 * d)) (ht : t ∈ Ico 0 (2 * d))
      (hst : s ≤ t) : intrinsicEDist S (γ s) (γ t) ≤ edist s t := by
    have hi : Icc 0 t ⊆ Ico 0 (2 * d) := fun _ h => ⟨h.1, h.2.trans_lt ht.2⟩
    rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact intrinsicEDist_interval_le (fun _ h => (hu _ (hi h)).1) (hl.mono hi) hs.1 hst le_rfl
  refine ⟨hm, hl.continuousOn, LipschitzOnWith.continuousOn (K := 1) ?_⟩
  intro s hs t ht
  rw [ENNReal.coe_one, one_mul]
  refine (hr _ (hm hs) _ (hm ht)).trans ?_
  rcases le_total s t with hst | hts
  · exact hdist s t hs ht hst
  · rw [intrinsicEDist_comm, edist_comm]
    exact hdist t s ht hs hts

end RemovableSingularityLean.IntrinsicFlux
