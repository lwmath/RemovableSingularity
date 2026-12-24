/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphUnique
public import RemovableSingularityLean.Weights.BandGraphFoot
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Matching a signed hit with the prescribed normal graph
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

theorem band_graph_landing (hb : 0 < b) (he : ‖e‖ = 1)
    (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w) (hv : tubeWallUnit S c e b j v)
    (hd : ∀ z ∈ ball 0 1, ‖fderiv ℝ v z‖ ≤ 1/12)
    {w : Plane} (hw : ‖w‖ ≤ 1) {n : E3} {a L : ℝ} (hL : 0 < L)
    (hn : ‖n‖ = 1) (hs : gapBaseNormal S x x = n ∨ gapBaseNormal S x x = -n)
    (hN : normalize (e - j w) = gapBaseNormal S x x ∨ normalize (e - j w) = -gapBaseNormal S x x)
    (hx : bandPoint x n a ∈ (fun y => c + b • (j y + v y • e)) '' ball 0 1)
    (hy : x + L • normalize (e - j w) ∈ (fun y => c + b • (j y + v y • e)) '' ball 0 1) :
    bandPoint x n a = x + L • normalize (e - j w) ∧ |a| * ‖x‖ = L := by
  let N := normalize (e - j w)
  have heq : N = n ∨ N = -n := by
    rcases hs with h|h <;> rcases hN with h'|h' <;> simp [N,h',h]
  have hunit : ‖N‖ = 1 := by rcases heq with h|h <;> simp [h,hn]
  obtain ⟨r,hr⟩ : ∃ r : ℝ, bandPoint x n a = x + r • N := by
    rcases heq with h|h
    · exact ⟨a * ‖x‖,by rw [h]; rfl⟩
    exact ⟨-(a * ‖x‖),by rw [h,neg_smul,smul_neg,neg_neg]; rfl⟩
  have H : bandPoint x n a = x + L • N := by
    refine band_graph_unique hb he hj hv hd hw hx hy (t := (r-L)*‖e-j w‖⁻¹) ?_
    rw [hr,mul_smul]
    change x + r • N - (x + L • N) = (r-L) • N
    module
  refine ⟨H,?_⟩
  have h := congrArg norm (add_left_cancel (show x + (a*‖x‖) • n = x + L • N from H))
  rwa [norm_smul,norm_smul,Real.norm_eq_abs,abs_mul,abs_norm,hn,hunit,
    Real.norm_of_nonneg hL.le,mul_one,mul_one] at h


end RemovableSingularityLean.Weights
