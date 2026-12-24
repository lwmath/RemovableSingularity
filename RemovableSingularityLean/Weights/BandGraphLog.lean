/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHProducts
public import RemovableSingularityLean.OneSidedCurvature.TubeBandRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Hölder bound on the logarithmic height differential independent of separation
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

private theorem rescale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} {γ C L h : ℝ} (hc : 0 < C) (hh : 0 < h)
    (hf : nhBound D γ (L*h) f) :
    nhBound D γ (C*L) (fun z => (C/h) • f z) := by
  constructor
  · intro z hz
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hf.1 z hz) (show 0 ≤ C/h by positivity)).trans_eq
      (by field_simp)
  intro x hx y hy
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hf.2 x hx y hy) (show 0 ≤ C/h by positivity)).trans_eq
    (by field_simp)

theorem band_graph_log {C L γ : ℝ} (hC : 1 ≤ C) (hh : 0 < H 0)
    (hs : ∀ z ∈ D, H 0 ≤ C * H z)
    (hv : nhBound D γ (L * H 0) H) (hd : nhBound D γ (L * H 0) (fderiv ℝ H)) :
    nhBound D γ (2*(2+4*(C*L))*(C*L)) (fun z => (H z)⁻¹ • fderiv ℝ H z) := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have h₀ : 0 < C / H 0 := by positivity
  have h := nh_inv (rescale hc hh hv) (by
    intro z hz
    rw [smul_eq_mul,div_mul_eq_mul_div,le_div_iff₀ hh]
    linarith only [hs z hz,hh])
  have he : (fun z => ((C / H 0) • H z)⁻¹ • ((C / H 0) • fderiv ℝ H z)) =
      (fun z => (H z)⁻¹ • fderiv ℝ H z) := by
    funext z
    rw [smul_eq_mul,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ h₀.ne',mul_one]
  rw [← he]
  exact nh_smul h (rescale hc hh hd)


end RemovableSingularityLean.Weights
