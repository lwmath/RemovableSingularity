/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphLog
public import RemovableSingularityLean.LocalGeometry.NHField
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedComponents
import Mathlib.Tactic.Positivity

/-!
# The chart normal and its derivative in ambient coordinates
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

private theorem post {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} {γ K : ℝ} (P : F →L[ℝ] E3) (hp : ‖P‖ ≤ 1)
    (hc : ∀ x ∈ D, DifferentiableAt ℝ f x)
    (hf : nhBound D γ K f) (hd : nhBound D γ K (fderiv ℝ f)) :
    let g := P ∘ f
    (∀ x ∈ D, DifferentiableAt ℝ g x) ∧ nhBound D γ K g ∧ nhBound D γ K (fderiv ℝ g) := by
  intro g
  have he (x) (hx : x ∈ D) := P.hasFDerivAt.comp x (hc x hx).hasFDerivAt
  have hb (v) : ‖P v‖ ≤ ‖v‖ :=
    (P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
  have hB (A : Plane →L[ℝ] F) : ‖P.comp A‖ ≤ ‖A‖ :=
    (P.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
  refine ⟨fun x hx => (he x hx).differentiableAt,
    ⟨fun x hx => (hb _).trans (hf.1 x hx),?_⟩,⟨?_,?_⟩⟩
  · intro x hx y hy
    simp only [g,Function.comp_apply,← map_sub]
    exact (hb _).trans (hf.2 x hx y hy)
  · intro x hx
    unfold g
    rw [(he x hx).fderiv]
    exact (hB _).trans (hd.1 x hx)
  intro x hx y hy
  unfold g
  rw [(he x hx).fderiv,(he y hy).fderiv,← ContinuousLinearMap.comp_sub]
  exact (hB _).trans (hd.2 x hx y hy)

theorem band_graph_normal (he : ‖e‖ = 1) (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w)
    {γ K : ℝ}
    (hc : ∀ x ∈ D, ContDiffAt ℝ 1 (fun z => graphNormalHorizontal (fderiv ℝ u z)) x ∧
      ContDiffAt ℝ 1 (fun z => graphNormalVertical (fderiv ℝ u z)) x)
    (hh : nhBound D γ K (fun z => graphNormalHorizontal (fderiv ℝ u z)))
    (hv : nhBound D γ K (fun z => graphNormalVertical (fderiv ℝ u z)))
    (hd : nhBound D γ K (fderiv ℝ (fun z => graphNormalHorizontal (fderiv ℝ u z))))
    (hd' : nhBound D γ K (fderiv ℝ (fun z => graphNormalVertical (fderiv ℝ u z)))) :
    let N := fun z => normalize (e - j (gradient u z))
    (∀ x ∈ D, DifferentiableAt ℝ N x) ∧ nhBound D γ (K+K) N ∧
      nhBound D γ (K+K) (fderiv ℝ N) := by
  intro N
  let A := j.toContinuousLinearMap
  let B := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hb : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    change ‖r • e‖ ≤ 1 * ‖r‖
    rw [norm_smul,he,one_mul,mul_one]
  let g := A ∘ (fun z => graphNormalHorizontal (fderiv ℝ u z))
  let h := B ∘ (fun z => graphNormalVertical (fderiv ℝ u z))
  obtain ⟨hg,hg₀,hg₁⟩ := post A j.norm_toContinuousLinearMap_le
    (fun x hx => (hc x hx).1.differentiableAt one_ne_zero) hh hd
  obtain ⟨hk,hk₀,hk₁⟩ := post B hb
    (fun x hx => (hc x hx).2.differentiableAt one_ne_zero) hv hd'
  have heq : N = g + h := by
    funext x
    obtain ⟨h₁,h₂⟩ := tube_fixed_components he hj u x 1
    rw [one_smul,sub_eq_add_neg,add_right_inj] at h₁
    rw [one_mul] at h₂
    change NormedSpace.normalize (e - j (gradient u x)) = j (graphNormalHorizontal (fderiv ℝ u x)) +
      graphNormalVertical (fderiv ℝ u x) • e
    rw [h₁,h₂,map_neg,map_smul,one_div,NormedSpace.normalize,smul_sub,sub_eq_add_neg,add_comm]
  rw [heq]
  refine ⟨fun x hx => (hg x hx).add (hk x hx),nh_add hg₀ hk₀,?_⟩
  have he' (x) (hx : x ∈ D) := fderiv_add (hg x hx) (hk x hx)
  constructor
  · intro x hx
    rw [he' x hx]
    exact (nh_add hg₁ hk₁).1 x hx
  intro x hx y hy
  rw [he' x hx,he' y hy]
  exact (nh_add hg₁ hk₁).2 x hx y hy


end RemovableSingularityLean.Weights
