/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
import RemovableSingularityLean.OneSidedCurvature.HigherGraphOverlap
import RemovableSingularityLean.OneSidedCurvature.HigherTensorOverlap
import RemovableSingularityLean.OneSidedCurvature.HigherWeakOverlap
import RemovableSingularityLean.OneSidedCurvature.HigherPointOverlap
import RemovableSingularityLean.OneSidedCurvature.HigherChartEntries
import RemovableSingularityLean.OneSidedCurvature.HigherGlueOverlap
import Mathlib.Tactic.NormNum

/-!
# The angular flux is independent of the graph almost everywhere

§4. On each small overlap the normal sign is constant.
Use the same change of frame for the tensor and its covariant weak
derivative. The sign of the frame determinant cancels in the rotation.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature.HigherFluxChart

open Metric MeasureTheory Set Topology Filter
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "disk" => ball (0 : Plane)
local notation "U" => ball (0 : E3) 1

variable {F : E3 → E3 → ℝ} {S : Set E3}

private theorem graph_small (A : HigherFluxChart F S) (y) (hy : y ∈ disk A.r) :
    ContDiffAt ℝ 2 A.X y ∧ ContDiffAt ℝ 1 A.N y ∧ ‖A.N y‖ = 1 ∧
    (∀ v, ⟪A.N y, D A.X y v⟫ = 0) ∧ A.X y ∈ S ∧ A.Q (A.X y - A.x) = y := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := A.graph y (ball_subset_ball A.hrR.le hy)
  exact ⟨h₁,h₂,h₃,h₄,h₅.1,h₆⟩

theorem agree (A B : HigherFluxChart F S) (hh : ∀ x ∈ U, ∀ z : E3, F x (-z) = F x z) :
    ∀ᵐ z ∂(surfaceMeasure E3).restrict ((S ∩ A.O) ∩ (S ∩ B.O)),
      A.L z = B.L z ∧ A.Y z = B.Y z := by
  apply higher_overlap_ae
  intro p hp q hq he
  have ho := (B.graph q (ball_subset_ball B.hrR.le hq)).2.2.2.2.2.2.1 _
    (isOpen_ball.mem_nhds hq)
  obtain ⟨_,ρ,c,M,ε,hρ,hc,_,hε,hs,hm,hi,h⟩ :=
    higher_graph_overlap hp hq he A.graph_small B.graph_small ho
  let Φ := fun y => B.Q (A.X y - B.x)
  let P := fun y => Matrix.of fun i j => ⟪B.E i (Φ y),A.E j y⟫
  have hdo (y) (hy : y ∈ ball p ρ) : ContDiffAt ℝ 1 Φ y ∧ B.X (Φ y) = A.X y ∧
      D Φ y = B.Q.comp (D A.X y) ∧ B.N (Φ y) = ε • A.N y :=
    ⟨(h y hy).1,(h y hy).2.1,(h y hy).2.2.1,(h y hy).2.2.2.2.2.2⟩
  have hT (y) (hy : y ∈ ball p ρ) :
      (∀ i j, ContDiffAt ℝ 1 (fun z => P z i j) y) ∧
      (P y).transpose * P y = 1 ∧ (∀ i, B.E i (Φ y) = ∑ j, P y i j • A.E j y) ∧
      B.T (Φ y) = ε • (P y * A.T y * (P y).transpose) := by
    rw [B.tensor,A.tensor]
    have h' := higher_tensor_overlap (Q₁ := A.Q) (E₁ := A.E) (E₂ := B.E) hh
      isOpen_ball hε hdo
    refine (fun hh => ⟨hh.1,hh.2.2⟩) (h' ?_ ?_ y hy)
    · intro z hz
      obtain ⟨_,hd,hn,_,hx,_,_,hE,he,ht,_,_,hb⟩ := A.graph z (ball_subset_ball A.hrR.le (hs hz))
      exact ⟨ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1) hx.2,hd,hn,hE,he,ht,hb⟩
    · intro z hz
      obtain ⟨_,hd,_,_,_,_,_,hE,he,ht,_⟩ := B.graph (Φ z) (ball_subset_ball B.hrR.le (hm hz))
      exact ⟨hd,hE,he,ht⟩
  let r := ρ / 2
  have hk : closedBall p r ⊆ ball p ρ := closedBall_subset_ball (half_lt_self hρ)
  have hu := ball_subset_closedBall.trans hk
  have hk' := (hk.trans hs).trans (ball_subset_ball A.hrR.le)
  have hd (y) (hy : y ∈ ball p r) := (hdo y (hu hy)).1
  have hd' (y) (hy : y ∈ ball p r) := (h y (hu hy)).2.2.2.2.1
  have hmap : MapsTo Φ (ball p r) (disk B.r) := hm.mono_left hu
  have hinj : InjOn Φ (ball p r) := hi.mono hu
  have hdt := weak_tensor_overlap (A := A) (B := B) (P := P) hk' hd hinj hmap hc hd'
    (fun y hy => (h y (hu hy)).2.2.2.2.2.1)
    (fun y hy => (hT y (hk hy)).1) (fun y hy => (hT y (hu hy)).2.2.2)
  have ha := A.weak_entries.filter_mono (ae_mono (Measure.restrict_mono_set volume
    (ball_subset_closedBall.trans hk')))
  have hb := B.weak_entries_comp hd hinj hmap hc hd'
  refine ⟨r,half_pos hρ,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,hdt,ha,hb] with y hy hdy hay hby
  obtain ⟨hΦ,hx,hD,_⟩ := hdo y (hu hy)
  obtain ⟨_,hp',he',ht'⟩ := hT y (hu hy)
  have heq := point_overlap_frame (A := A) (B := B) (P := P) (hs (hu hy)) (hmap hy)
    hx.symm hε hΦ rfl hD (Eventually.of_forall fun _ => rfl) hp' he' ht' hdy hay hby
  rwa [hx] at heq

end RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
