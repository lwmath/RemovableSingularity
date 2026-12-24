/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakTest
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differentiating a vector-valued function of the slope

§2. Express the first derivative as a sum of scalar Hessian
entries multiplied by C¹ vector coefficients. This avoids
differentiating the original C² graph three times classically.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace Metric MeasureTheory Set Topology Filter
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)

variable {p : ℝ≥0∞} {r : ℝ}

/-- Gradient regularity including the Riesz identification. -/
theorem jo_slope_contDiffAt {u : Plane → ℝ} {x : Plane} (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (gradient u) x :=
  (toDual ℝ Plane).symm.contDiff.contDiffAt.comp x
    (hu.fderiv_right (m := 1) (by decide))

/-- Expansion of the derivative in the orthonormal basis used by
the weak derivative identities of the graph bound. -/
theorem jo_slope_direction {u : Plane → ℝ} {x : Plane} (hu : ContDiffAt ℝ 2 u x)
    {F : Plane → V} (hF : ContDiff ℝ 2 F) (i : Fin 2) :
    D (fun z => F (gradient u z)) x (e i) =
      ∑ j, D (D u) x (e i) (e j) • D F (gradient u x) (e j) := by
  let G := (toDual ℝ Plane).symm.toContinuousLinearMap.comp (D (D u) x)
  have hg : HasFDerivAt (gradient u) G x :=
    (toDual ℝ Plane).symm.toContinuousLinearMap.hasFDerivAt.comp x
      ((hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have he (v w : Plane) : ⟪w, G v⟫ = D (D u) x v w := by
    rw [real_inner_comm]
    exact toDual_symm_apply
  have hd := (hF.differentiable (by decide) (gradient u x)).hasFDerivAt.comp x hg
  rw [show D (fun z => F (gradient u z)) x = _ from hd.fderiv,
    ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← (e).sum_repr' (G (e i)), map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, he]

end RemovableSingularityLean.LocalGeometry
