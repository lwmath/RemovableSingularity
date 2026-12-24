/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeJetModel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.NormNum

/-!
# Identifying the density on the affine height model

§4. Apply the chain rule before evaluating at the
base point. Homogeneity recovers the two values from the joint
derivatives at the corresponding normals.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology NormedSpace InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "W" => E3 × E3
local notation "G₁" => W →L[ℝ] ℝ
local notation "Jet" => E3 × G₁ × (W →L[ℝ] G₁)
local notation "Point" => E3 × ℝ × G₁
local notation "Data" => (E3 × (E3 →L[ℝ] E3)) × Jet × Jet
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1 / 2)

variable {F : E3 → E3 → ℝ} {x n : E3}
local notation "J" => Function.uncurry F

theorem tube_jet_euler (hg : ContDiffAt ℝ 3 J (x,n))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) :
    D J (x,n) (0,n) = F x n := by
  have hd := (hg.differentiableAt (by decide)).hasFDerivAt.comp n
    ((hasFDerivAt_const (𝕜 := ℝ) x n).prodMk (hasFDerivAt_id n))
  have h := hd.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ))
  rw [one_smul] at h
  apply h
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  change F x (t • n) = t * F x n
  rw [hh, abs_of_pos ht]

private theorem tube_jet_vertical (hd : DifferentiableAt ℝ J (x,n)) :
    D (F x) n = (D J (x,n)).comp (ContinuousLinearMap.inr ℝ E3 E3) := by
  exact (hd.hasFDerivAt.comp n
    ((hasFDerivAt_const (𝕜 := ℝ) x n).prodMk (hasFDerivAt_id n))).fderiv

theorem tube_jet_model_eq {v : E3} (hv : v ≠ 0) (L : E3 →L[ℝ] E3)
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hf : ContDiffAt ℝ 3 J (x,n))
    (hg : ContDiffAt ℝ 3 J (x,normalize v)) (hp : F x (normalize v) ≠ 0) :
    let T := fun a => (a,D J (x,a),D (D J) (x,a))
    tubeJet F v L (x,n) = tubeJetModel ((v,L),T (normalize v),T n) := by
  intro T
  let V := fun y => v + L (y - x)
  let Z := fun y => (y,normalize (V y))
  let P := fun y => (V y,J (Z y),D J (Z y))
  let Y := fun y => tubeGenerator F y (V y)
  have he : V x = v := by simp [V]
  have hZ : Z x = (x,normalize v) := by simp only [Z,he]
  have hV : HasFDerivAt V L x := by
    have H := (L.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x)).const_add v
    rw [ContinuousLinearMap.comp_id] at H
    exact H
  have hn : ContDiffAt ℝ 2 (normalize : E3 → E3) (V x) := by
    rw [he]
    exact ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id
  have hz := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    ((hn.differentiableAt (by decide)).hasFDerivAt.comp x hV)
  have hg' : ContDiffAt ℝ 3 J (Z x) := hZ.symm ▸ hg
  have hP := hV.prodMk (((hg'.differentiableAt (by decide)).hasFDerivAt.comp x hz).prodMk
    (((hg'.fderiv_right (m := 2) le_rfl).differentiableAt (by decide)).hasFDerivAt.comp x hz))
  have ha : ContDiffAt ℝ 2 tubeGenValue (P x) := by
    apply tube_gen_value_smooth
    · exact he.trans_ne hv
    · change J (Z x) ≠ 0
      rw [hZ]
      exact hp
  have hy : Y =ᶠ[𝓝 x] tubeGenValue ∘ P := by
    have hc : ContinuousAt Z x := hz.continuousAt
    filter_upwards [hc.eventually (hg'.eventually (by simp))] with y h
    change tubeGenerator F y (V y) = _
    simp only [tubeGenerator, gradient]
    rw [tube_jet_vertical (h.differentiableAt (by decide))]
    rfl
  have hY := ((ha.differentiableAt (by decide)).hasFDerivAt.comp x hP).congr_of_eventuallyEq hy
  have hx : D (fun y => F y n) x =
      (D J (x,n)).comp (ContinuousLinearMap.inl ℝ E3 E3) := by
    have H := ((hf.differentiableAt (by decide)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) n x))).fderiv
    exact H
  change firstVariationDensity F Y x n = _
  unfold firstVariationDensity
  rw [hx, tube_jet_vertical (hf.differentiableAt (by decide)),hY.fderiv,hy.eq_of_nhds]
  simp only [tubeJetModel, T, Function.comp_apply, P, Z, he, tube_jet_euler hf hh,
    tube_jet_euler hg hh]
  rfl

end RemovableSingularityLean.OneSidedCurvature
