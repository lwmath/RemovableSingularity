/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOAreaCancel
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Weak commutation on a graph patch

§2 and §2. Localize the unit normal outside the
support of the test to commute the mixed derivatives in the weak
identity. This uses only C¹ regularity on the patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

open Set Metric MeasureTheory Filter Topology

private theorem jo_extend_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Plane → V} {r : ℝ} (hc : ∀ x ∈ ball 0 r, ContDiffAt ℝ 1 F x)
    (ht : tsupport F ⊆ ball 0 r) : ContDiff ℝ 1 F := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport F
  · exact hc x (ht hx)
  · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport F) |>.eventually_mem hx]
      with y hy using image_eq_zero_of_notMem_tsupport hy

/-- Weak equality of mixed derivatives paired with a covector test
supported in the chart. -/
theorem jo_commute {r : ℝ} {U : Plane → Space →L[ℝ] ℝ} {N : Plane → Space}
    (hU : ∀ x ∈ ball 0 r, ContDiffAt ℝ 1 U x)
    (hUs : HasCompactSupport U) (hUt : tsupport U ⊆ ball 0 r)
    (hN : ∀ x ∈ ball 0 r, ContDiffAt ℝ 1 N x) (i j : Plane) :
    (∫ x in ball 0 r, D U x j (D N x i) - D U x i (D N x j)) = 0 := by
  obtain ⟨A, hA, hs, ha⟩ := exists_compact_between hUs isOpen_ball hUt
  obtain ⟨B, hB, hab, hb⟩ := exists_compact_between hA isOpen_ball ha
  obtain ⟨χ, hχ, -, hχB, hχA⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_interior hA.isClosed hab
  let V := fun x => χ x • N x
  have ht : tsupport V ⊆ B := by
    refine closure_minimal ?_ hB.isClosed
    intro x hx
    apply interior_subset
    rw [← hχB]
    intro hz
    exact hx (show χ x • N x = 0 by rw [hz, zero_smul])
  have hv : ContDiff ℝ 1 V :=
    jo_extend_zero (fun x hx => hχ.contDiffAt.smul (hN x hx)) (ht.trans hb)
  have he (x : Plane) : D U x j (D N x i) - D U x i (D N x j) =
      D U x j (D V x i) - D U x i (D V x j) := by
    by_cases hx : x ∈ tsupport U
    · have h : V =ᶠ[𝓝 x] N := by
        filter_upwards [isOpen_interior.eventually_mem (hs hx)] with y hy
        exact (show χ y • N y = N y by rw [(hχA y).mp (interior_subset hy), one_smul])
      rw [h.fderiv_eq (𝕜 := ℝ)]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  simp only [he]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [fderiv_of_notMem_tsupport ℝ (mt (@hUt x) hx)])]
  exact jo_global_commute (jo_extend_zero hU hUt) hv hUs
    (hB.of_isClosed_subset (isClosed_tsupport V) ht) i j

end RemovableSingularityLean.LocalGeometry
