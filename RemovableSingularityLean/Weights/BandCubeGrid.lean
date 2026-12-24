/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGridShift
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted boundary strips for the shell grids

§6. Choose the shell shift first. A single relative
translation per coordinate works for all the shells together.
-/

public section

namespace RemovableSingularityLean.Weights

open Set MeasureTheory Real

@[expose] noncomputable def bandShellRadius (t : ℝ) (x : E3) : ℝ :=
  exp (-((⌊logRadius x - t⌋ : ℝ) + t))

@[expose] noncomputable def bandCubeCoord (p t : ℝ) (i : Fin 3) (x : E3) : ℝ :=
  x i / (p * bandShellRadius t x)

@[expose] noncomputable def bandCube (p t : ℝ) (u : Fin 3 → ℝ) (x : E3) :
    ℤ × (Fin 3 → ℤ) := (⌊logRadius x - t⌋, fun i => ⌊bandCubeCoord p t i x - u i⌋)

@[expose] noncomputable def bandFaces (ε p t : ℝ) (u : Fin 3 → ℝ) : Set E3 :=
  bandStrip logRadius ε t ∪ ⋃ i, bandStrip (bandCubeCoord p t i) ε (u i)

private theorem band_coord_measurable (p t : ℝ) (i : Fin 3) :
    Measurable (bandCubeCoord p t i) := by
  have hl : Measurable logRadius := measurable_norm.log.neg
  have hf : Measurable fun x : E3 => (⌊logRadius x - t⌋ : ℝ) :=
    (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (hl.sub measurable_const).floor
  exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.measurable.div
    (measurable_const.mul (hf.add measurable_const).neg.exp)

theorem band_cube_measurable (p t : ℝ) (u : Fin 3 → ℝ) :
    Measurable (bandCube p t u) := by
  have hl : Measurable logRadius := measurable_norm.log.neg
  exact (hl.sub measurable_const).floor.prodMk
    (Measurable.of_eval fun i => ((band_coord_measurable p t i).sub measurable_const).floor)

theorem band_cube_grid (ν : Measure E3) [IsFiniteMeasure ν] (p : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ico (0:ℝ) 1, ∃ u : Fin 3 → ℝ, (∀ i, u i ∈ Ico (0:ℝ) 1) ∧
      MeasurableSet (bandFaces ε p t u) ∧
      ν.real (bandFaces ε p t u) ≤ 24*ε * ν.real univ := by
  have hl : Measurable logRadius := measurable_norm.log.neg
  obtain ⟨t,ht,ht'⟩ := band_grid_shift ν hl hε
  choose u hu hu' using fun i => band_grid_shift ν (band_coord_measurable p t i) hε
  refine ⟨t,ht,u,hu,(band_strip_measurable hl _ _).union
    (MeasurableSet.iUnion fun i => band_strip_measurable (band_coord_measurable p t i) _ _),?_⟩
  let B i := bandStrip (bandCubeCoord p t i) ε (u i)
  refine (measureReal_union_le _ _).trans ((add_le_add ht'
    ((measureReal_iUnion_fintype_le B).trans
      (Finset.sum_le_sum (fun i _ => hu' i)))).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end RemovableSingularityLean.Weights
