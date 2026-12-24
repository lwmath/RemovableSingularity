/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVAtlas
import RemovableSingularityLean.LocalGeometry.SVExtend
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Simultaneous compact scalar and normal extensions in a patch

§2. The two ambient extensions agree on the whole surface
through the prescribed chart speed, including zero on the exterior
of the isolating open set.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {M W : Set E3} {N : E3 → E3} {u : E3 → ℝ}

/-- Lift the scalar speed and its normal multiple in the same patch. -/
theorem sv_lift_test (ho : IsOpen W) (hm : M ⊆ W) (p : SVPatch M N)
    {w : Plane → ℝ} (hw : ContDiff ℝ 1 w) (hk : HasCompactSupport w)
    (ht : tsupport w ⊆ ball 0 p.r) :
    ∃ (v : E3 → ℝ) (Y : E3 → E3), ContDiff ℝ 1 v ∧ ContDiff ℝ 1 Y ∧ tsupport Y ⊆ W ∧
      (∀ y ∈ M, Y y = v y • N y) ∧ (∀ x ∈ ball 0 p.r, v (p.X x) = w x) ∧
      (∀ y ∈ M, v y ≠ 0 → y ∈ p.X '' tsupport w) := by
  have hx : p.X '' ball 0 p.r ⊆ W ∩ p.O := by
    rw [← p.hiso]
    exact inter_subset_inter hm (Subset.refl _)
  obtain ⟨Y, hY, hYt, hYw⟩ :=
    sv_extend p.hc p.hN p.hQ p.hinv (ho.inter p.ho) hx hw hk ht
  have hK : IsCompact (p.X '' tsupport w) :=
    IsCompact.image_of_continuousOn hk fun x hx' =>
      (p.hc x (ball_subset_closedBall (ht hx'))).continuousAt.continuousWithinAt
  obtain ⟨L, -, hKL, hLO⟩ := exists_compact_between hK p.ho
    (((image_mono ht).trans hx).trans inter_subset_right)
  obtain ⟨χ, hχ, -, hχL, hχK⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) isOpen_interior hK.isClosed hKL
  let v := fun y => χ y * w (p.Q y)
  have he x (h : x ∈ ball 0 p.r) : v (p.X x) = w x := by
    unfold v
    rw [p.hinv x (ball_subset_closedBall h)]
    by_cases hz : x ∈ tsupport w
    · rw [(hχK _).mp (mem_image_of_mem p.X hz), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hv y (h : v y ≠ 0) : y ∈ p.O := by
    apply hLO
    apply interior_subset
    rw [← hχL]
    exact left_ne_zero_of_mul h
  refine ⟨v, Y, hχ.mul (hw.comp p.hQ), hY, hYt.trans inter_subset_left, ?_, he, ?_⟩
  · intro y hy
    by_cases h : y ∈ p.O
    · obtain ⟨x, hx', rfl⟩ := show y ∈ p.X '' ball 0 p.r from p.hiso ▸ ⟨hy,h⟩
      rw [he x hx', hYw x (ball_subset_closedBall hx')]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport Y from fun hy' => h (hYt hy').2),
        not_ne_iff.mp (mt (hv y) h), zero_smul]
  · intro y hy hn
    obtain ⟨x, hx', rfl⟩ := show y ∈ p.X '' ball 0 p.r from p.hiso ▸ ⟨hy,hv y hn⟩
    rw [he x hx'] at hn
    exact mem_image_of_mem _ (subset_tsupport _ hn)

end RemovableSingularityLean.LocalGeometry
