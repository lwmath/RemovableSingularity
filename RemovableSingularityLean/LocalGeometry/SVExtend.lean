/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extension of a normal velocity off a graph

§2. Pull the normal speed back along the graph projection
and cut it off in the ambient window. The normal need only be C¹
where the scalar speed is supported.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A compactly supported C¹ normal velocity on a graph extends to a C¹
ambient velocity supported in any open window containing the patch. -/
theorem sv_extend {X N : Plane → E3} {Q : E3 → Plane} {W : Set E3} {r : ℝ} {u : Plane → ℝ}
    (hc : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 X x)
    (hN : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 N x)
    (hQ : ContDiff ℝ 1 Q) (hinv : ∀ x ∈ closedBall 0 r, Q (X x) = x)
    (hW : IsOpen W) (hX : X '' ball 0 r ⊆ W)
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (ht : tsupport u ⊆ ball 0 r) :
    ∃ Y : E3 → E3, ContDiff ℝ 1 Y ∧ tsupport Y ⊆ W ∧
      ∀ y ∈ closedBall 0 r, Y (X y) = u y • N y := by
  let V := fun x => u x • N x
  have hV : ContDiff ℝ 1 V := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport u
    · exact hu.contDiffAt.smul (hN x (ball_subset_closedBall (ht hx)))
    · apply (contDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq
      filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport u) |>.eventually_mem hx]
        with y hy
      simp only [V, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hK : IsCompact (X '' tsupport u) :=
    IsCompact.image_of_continuousOn hk fun x hx =>
      (hc x (ball_subset_closedBall (ht hx))).continuousAt.continuousWithinAt
  obtain ⟨L, hL, hKL, hLW⟩ :=
    exists_compact_between hK hW ((image_mono ht).trans hX)
  obtain ⟨χ, hχ, -, hχL, hχK⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) isOpen_interior hK.isClosed hKL
  refine ⟨fun z => χ z • V (Q z), hχ.smul (hV.comp hQ), ?_, ?_⟩
  · refine Subset.trans (closure_minimal ?_ hL.isClosed) hLW
    intro z hz
    apply interior_subset
    rw [← hχL]
    intro he
    exact hz (show χ z • V (Q z) = 0 by rw [he, zero_smul])
  · intro y hy
    change χ (X y) • V (Q (X y)) = u y • N y
    rw [hinv y hy]
    by_cases h : y ∈ tsupport u
    · rw [(hχK _).mp (mem_image_of_mem X h), one_smul]
    · simp [V, image_eq_zero_of_notMem_tsupport h]

end RemovableSingularityLean.LocalGeometry
