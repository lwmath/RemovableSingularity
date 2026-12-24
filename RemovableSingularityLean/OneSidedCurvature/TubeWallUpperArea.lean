/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.NormNum

/-!
# Area of a section over an arbitrary open base

§4. The derivative bound gives a two-Lipschitz map on each
ball contained in the base. Partition a countable subcover into
disjoint Borel pieces in the plane and use subadditivity on the
images. The base need not be connected.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory
open scoped ENNReal NNReal ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_wall_upper_area {A : Set Plane} {u : Plane → E3} (ho : IsOpen A)
    (hu : ∀ y ∈ A, ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2) :
    surfaceMeasure E3 (u '' A) ≤ 4 * surfaceMeasure Plane A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  let : Nonempty A := hA.to_subtype
  choose r hr hs using fun x : A => Metric.isOpen_iff.mp ho x x.property
  let U := fun x : A => ball (x : Plane) (r x)
  obtain ⟨a, ha⟩ := (IsLindelof.of_coe (s := A)).indexed_countable_subcover U
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩)
  let T := U ∘ a
  have he : (⋃ j, disjointed T j) = A := by
    rw [iUnion_disjointed]
    exact Subset.antisymm (iUnion_subset fun j => hs (a j)) ha
  have hm : ∀ j, MeasurableSet (disjointed T j) :=
    MeasurableSet.disjointed (f := T) (fun _ => isOpen_ball.measurableSet)
  rw [← he, image_iUnion, measure_iUnion (disjoint_disjointed T) hm, ← ENNReal.tsum_mul_left]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun j => ?_)
  have hl : LipschitzOnWith 2 u (T j) := by
    refine (convex_ball (a j : Plane) (r (a j))).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz => (hu z (hs _ hz)).1.differentiableAt (by decide)) ?_
    intro z hz
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat]
    exact (hu z (hs _ hz)).2
  have hb := (hl.mono (disjointed_subset T j)).hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [ENNReal.rpow_two, ENNReal.coe_two] at hb
  norm_num at hb
  simp only [surfaceMeasure, smul_apply, smul_eq_mul]
  rw [mul_left_comm 4]
  exact mul_le_mul_right hb _

end RemovableSingularityLean.OneSidedCurvature
