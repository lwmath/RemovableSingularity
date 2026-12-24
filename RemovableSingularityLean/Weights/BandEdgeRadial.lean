/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JORadial
public import RemovableSingularityLean.LocalGeometry.SVShape
public import RemovableSingularityLean.OrderedLine.Crossing
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Removing the radial component from the edge average

§6. Tangent projection commutes with the
interpolated entry mean. The fiber Hessian annihilates the discarded
normal component in the second slot.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter MeasureTheory InnerProductSpace LocalGeometry OrderedLine
open scoped RealInnerProductSpace

theorem band_edge_radial {F : E3 → E3 → ℝ} {x n : E3}
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ (v : E3) (t : ℝ), F x (t • v) = |t| * F x v)
    (s : Finset ℝ) (m k : ℝ → ℝ) (θ T : ℝ) (Y Z : ℝ → E3) :
    let Q := fun (_ : Bias) (_ y : ℝ) => (toDual ℝ E3).symm (joP F (x,n) (Y y))
    edgeAverage s m k θ T Q (fun y => svProj n (Z y)) 0 = edgeAverage s m k θ T Q Z 0 := by
  intro Q
  have hmean (y : ℝ) (u : Bias) (q : ℝ) :
      entryMean s m (fun z => svProj n (Z z)) 0 y u q =
        svProj n (entryMean s m Z 0 y u q) := by
    simp only [entryMean, map_smul, map_add, map_sum]
  have hQ (u : Bias) (y : ℝ) (v : E3) : ⟪Q u 0 y, svProj n v⟫ = ⟪Q u 0 y, v⟫ := by
    change ⟪Q u 0 y, v - ⟪n, v⟫ • n⟫ = _
    have hz : ⟪Q u 0 y, n⟫ = 0 := toDual_symm_apply.trans (joP_radial hg hh (Y y)).2
    rw [inner_sub_right, real_inner_smul_right, hz, mul_zero, sub_zero]
  unfold edgeAverage
  refine integral_congr_ae (Eventually.of_forall fun u => Finset.sum_congr rfl fun y _ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [hmean, ← map_sub (svProj n), hQ u y]

end RemovableSingularityLean.Weights
