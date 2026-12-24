/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import RemovableSingularityLean.LocalGeometry.SLScale
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp

/-!
# Normalizing the Hessian at a curvature peak

§5. The slope-preserving dilation multiplies the Hessian
by the spatial scale. Dividing the height once more by the product of
the spatial scale and the peak height leaves the factor `H⁻¹`.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open LocalGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

theorem flux_peak_scale (u : Plane → ℝ) (x : Plane) {r H : ℝ} (hr : 0 < r) (hH : 0 < H) :
    ∃ v : Plane → ℝ, ∀ y : Plane, ContDiffAt ℝ 2 u (x + r • y) →
      ContDiffAt ℝ 2 v y ∧ D (D v) y = H⁻¹ • D (D u) (x + r • y) := by
  let w := fun z => r⁻¹ * u (x + r • z)
  refine ⟨(r*H)⁻¹ • w, fun y hy => ⟨?_,?_⟩⟩
  · have hc : ContDiffAt ℝ 2 (fun z => x + r • z) y :=
      contDiffAt_const.add (contDiffAt_id.const_smul r)
    have hw : ContDiffAt ℝ 2 w y :=
      (hy.comp (f := fun z => x + r • z) y hc).const_smul r⁻¹
    exact hw.const_smul (r*H)⁻¹
  have hw : D (D w) y = r • D (D u) (x + r • y) := (slope_scale u x hr).2.1 y
  have he : (r*H)⁻¹ * r = H⁻¹ := by field_simp
  rw [fderiv_const_smul_field]
  refine (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := D w) (r*H)⁻¹) y).trans ?_
  rw [Pi.smul_apply, hw, smul_smul, he]

end RemovableSingularityLean.IntrinsicFlux
