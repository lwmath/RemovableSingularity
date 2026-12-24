/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrame
public import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
public import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tangent gradients of the actual heights

The projection is needed for arbitrary ambient extensions. The vertical
Hessian kills both normal components in the coefficient contraction.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {F : E3 → E3 → ℝ} {ν : E3} {e A : Fin 2 → E3} {W : E3 → ℝ}
  {k : ℝ → ℝ} {θ J L : ℝ}

@[expose] noncomputable def bandHeight (p : E3 → E3) (a : ℝ → E3 → ℝ)
    (y : ℝ) (z : E3) : ℝ := |a y z| * ‖p z‖

@[expose] noncomputable def bandTangent (ν : E3) (u : E3 → ℝ) (x : E3) : E3 :=
  svProj ν ((toDual ℝ E3).symm (fderiv ℝ u x))

theorem band_height_tangent (hf : bandFrame S M δ i x p n s a) (hx : 0 < ‖x‖)
    {y : ℝ} (hy : y ∈ s) (hne : y ≠ 0) (ν : E3) :
    let h := bandHeight p a y
    0 < h x ∧ DifferentiableAt ℝ h x ∧
      (‖x‖ / h x) • bandTangent ν h x = svProj ν (bandRaise x (bandHeightForm p a x y)) := by
  intro h
  have ha := (hf.2.2.2.2.2.2.2.2.2.1 y hy).trans_ne hne
  have hr : 0 < ‖p x‖ := by rwa [hf.1]
  have hp : 0 < h x := mul_pos (abs_pos.mpr ha) hr
  have hd : DifferentiableAt ℝ h x := by
    have hc := (hf.2.2.2.2.2.2.2.2.2.2.2.1 y hy).1
    exact ((hc.abs ha).mul (hf.2.1.norm ℝ (norm_pos_iff.mp hr))).differentiableAt one_ne_zero
  refine ⟨hp,hd,?_⟩
  have he : bandHeightForm p a x y = (h x)⁻¹ • fderiv ℝ h x :=
    (hd.hasFDerivAt.log hp.ne').fderiv
  rw [he,map_smul,map_smul]
  change _ = (h x)⁻¹ • svProj ν (‖x‖ • (toDual ℝ E3).symm (fderiv ℝ h x))
  rw [map_smul,smul_smul,mul_comm,← div_eq_mul_inv]
  rfl

theorem band_tangent_pair (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) (v w : E3) :
    joP F (x,ν) (svProj ν v) (svProj ν w) = joP F (x,ν) v w := by
  change joP F (x,ν) (v - ⟪ν,v⟫ • ν) (w - ⟪ν,w⟫ • ν) = _
  rw [map_sub (joP F (x,ν) _),map_smul,(joP_radial hg hh _).2,smul_zero,sub_zero,
    map_sub,map_smul,sub_apply,smul_apply,(joP_radial hg hh _).1,smul_zero,sub_zero]

end RemovableSingularityLean.Weights
