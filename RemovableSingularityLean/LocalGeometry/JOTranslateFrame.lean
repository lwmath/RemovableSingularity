/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Tactic.FinCases

/-!
# Dual frames in a surface patch

§2. Resolve ambient translations in chart coordinates
by a pair of reciprocal tangent vectors.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem jo_dual_expand {n : E3} {T Y : Fin 2 → E3}
    (hn : ‖n‖ = 1) (ht : ∀ i, ⟪n, T i⟫ = 0) (hy : ∀ i, ⟪n, Y i⟫ = 0)
    (hd : ∀ i j, ⟪Y i, T j⟫ = if i = j then 1 else 0) (v : E3) :
    (∑ i, ⟪Y i, v⟫ • T i) = v - ⟪n, v⟫ • n := by
  let t : Fin 3 → E3 := ![T 0, T 1, n]
  let y : Fin 3 → E3 := ![Y 0, Y 1, n]
  have hny i : ⟪Y i, n⟫ = 0 := (real_inner_comm n _).trans (hy i)
  have he (i j : Fin 3) : ⟪y i, t j⟫ = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [y, t, hd, hn, ht, hny]
  have hi : LinearIndependent ℝ t := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have h := congrArg (fun z => ⟪y i, z⟫) hg
    simpa [inner_sum, real_inner_smul_right, he] using h
  let c := Module.Basis.mk hi (hi.span_eq_top_of_card_eq_finrank (by simp)).ge
  have hc : ∑ i, c.repr v i • t i = v := by
    simpa only [c, Module.Basis.coe_mk] using c.sum_repr v
  have hf i : c.repr v i = ⟪y i, v⟫ := by
    simpa [inner_sum, real_inner_smul_right, he] using congrArg (fun z => ⟪y i, z⟫) hc
  simp only [hf, Fin.sum_univ_three] at hc
  rw [eq_sub_iff_add_eq, Fin.sum_univ_two]
  exact hc

end RemovableSingularityLean.LocalGeometry
