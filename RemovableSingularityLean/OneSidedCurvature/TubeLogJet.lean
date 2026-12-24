/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogSJet
public import RemovableSingularityLean.OneSidedCurvature.TubeLogMetric
import RemovableSingularityLean.OneSidedCurvature.TubeLogQuotient
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Intrinsic jets in the logarithmic test

§4. The squared length and the weight do not depend on
the sign of the normal. Each numerator follows the sign of its tilt
component. The formulas use only first derivatives of the metric.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

/-- Squared regularized tilt in the reference metric. -/
@[expose] noncomputable def tubeLogSquare (F : E3 → E3 → ℝ) (e : E3)
    (w : E3 → ℝ) (N : E3 → E3) (τ : ℝ) (x : E3) : ℝ :=
  let h := graphHeight e w
  let v := svProj (leafNormal h x) (N x)
  ⟪tubeMetric F x (leafNormal h x) v,v⟫ + (h x + τ) ^ 2

/-- Component of the reference metric applied to the tilt. -/
@[expose] noncomputable def tubeLogComponent (F : E3 → E3 → ℝ) (e t : E3)
    (w : E3 → ℝ) (N : E3 → E3) (x : E3) : ℝ :=
  let n := leafNormal (graphHeight e w) x
  ⟪t,tubeMetric F x n (svProj n (N x))⟫

/-- Height and tilt weight for the direct estimate. -/
@[expose] noncomputable def tubeLogWeight (F : E3 → E3 → ℝ) (e : E3)
    (w : E3 → ℝ) (N : E3 → E3) (τ β η : ℝ) (x : E3) : ℝ :=
  (graphHeight e w x + τ) ^ (-β) * tubeLogSquare F e w N τ x ^ (η / 2)

theorem tube_log_jet {x : E3} {g w : E3 → ℝ} {e : E3} {τ : ℝ}
    (hs : embedded_surface S) (hx : x ∈ S)
    (β η : ℝ) :
    let N := leafNormal g
    let h := graphHeight e w
    let H := fun y => h y + τ
    let A := fun y => tubeMetric F y (leafNormal h y)
    let v := fun y => svProj (leafNormal h y) (N y)
    let b := fun t => tubeLogComponent F e t w N
    let s := tubeLogSquare F e w N τ
    let m := tubeLogWeight F e w N τ β η
    0 < s x → 0 < H x → DifferentiableAt ℝ v x →
    DifferentiableAt ℝ A x → DifferentiableAt ℝ H x →
    DifferentiableAt ℝ s x ∧ DifferentiableAt ℝ m x ∧
    gapBaseGradient S m x = m x • ((η / (2 * s x)) • gapBaseGradient S s x -
      (β / H x) • gapBaseGradient S H x) ∧
    ∀ t, DifferentiableAt ℝ (fun y => b t y / s y) x ∧
      gapBaseGradient S (fun y => b t y / s y) x =
        (s x)⁻¹ • gapBaseGradient S (b t) x - (b t x / s x ^ 2) • gapBaseGradient S s x := by
  intro N h H A v b s m hp hh hv ha hH
  have hb : DifferentiableAt ℝ (fun y => A y (v y)) x := ha.clm_apply hv
  have hd : DifferentiableAt ℝ s x := (hb.inner ℝ hv).add (hH.pow 2)
  have h₁ := hH.hasFDerivAt.rpow_const (p := -β) (Or.inl hh.ne')
  have h₂ := hd.hasFDerivAt.rpow_const (p := η / 2) (Or.inl hp.ne')
  refine ⟨hd,h₁.differentiableAt.mul h₂.differentiableAt,
    tube_log_weight hs hx hH hd hh hp β η,?_⟩
  intro t
  have ht : DifferentiableAt ℝ (b t) x := (differentiableAt_const t).inner ℝ hb
  refine ⟨?_,tube_log_quotient hs hx ht hd hp⟩
  have hi := hd.hasFDerivAt.rpow_const (p := -1) (Or.inl hp.ne')
  simpa only [Real.rpow_neg_one,div_eq_mul_inv] using ht.fun_mul hi.differentiableAt

end RemovableSingularityLean.OneSidedCurvature
