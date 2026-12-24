/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphGerm
public import RemovableSingularityLean.Weights.BandGraphLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# The two endpoint differentials in a common graph chart
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

open NormedSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

variable {S : Set E3} {c x e : E3} {j : Plane →ₗᵢ[ℝ] E3}
  {u v H : Plane → ℝ} {b : ℝ} {z : Plane}

theorem band_graph_forms {p f : E3 → E3} {a : E3 → ℝ} {F : Plane → E3}
    {q : E3 → Plane} {P : E3 →L[ℝ] E3} {Q : E3 →L[ℝ] Plane}
    (hb : 0 < b) (hH : 0 < H z) (hc : DifferentiableAt ℝ H z)
    (hd : DifferentiableAt ℝ F z) (hp : HasFDerivAt p P x)
    (hq : q x = z) (hD : HasFDerivAt q (b⁻¹ • Q) x)
    (he : ∀ᶠ y in 𝓝 x, f y = p y + b • F (q y) ∧ |a y| * ‖p y‖ = b * H (q y)) :
    fderiv ℝ f x = P + (fderiv ℝ F z).comp Q ∧
    fderiv ℝ (fun y => log (|a y| * ‖p y‖)) x =
      b⁻¹ • (((H z)⁻¹ • fderiv ℝ H z).comp Q) := by
  have hf : HasFDerivAt F (fderiv ℝ F z) (q x) := by rw [hq]; exact hd.hasFDerivAt
  have hh : HasFDerivAt H (fderiv ℝ H z) (q x) := by rw [hq]; exact hc.hasFDerivAt
  constructor
  · have h := (hp.add ((hf.comp x hD).const_smul b)).congr_of_eventuallyEq
      (f₁ := f) (he.mono fun _ h => h.1)
    rw [h.fderiv]
    congr 1
    ext w : 1
    simp only [smul_apply,ContinuousLinearMap.comp_apply,map_smul,
      smul_inv_smul₀ hb.ne']
  have hpos : 0 < b * H (q x) := by rw [hq]; exact mul_pos hb hH
  have h := (((hh.comp x hD).const_smul b).log hpos.ne').congr_of_eventuallyEq
    (f₁ := fun y => log (|a y| * ‖p y‖)) (he.mono fun _ h => congrArg log h.2)
  rw [h.fderiv]
  ext w
  simp only [smul_apply,ContinuousLinearMap.comp_apply,map_smul,
    Pi.smul_apply,Function.comp_apply,hq,smul_eq_mul]
  field_simp


end RemovableSingularityLean.Weights
