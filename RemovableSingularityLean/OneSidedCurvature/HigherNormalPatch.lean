/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherWeakGraph
import RemovableSingularityLean.LocalGeometry.JOWeakChain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# An actual weak normal on a stationary patch

§4. The chart at the center is unscaled. Its inverse is the
fixed horizontal projection, and all second derivatives of its normal
are weak derivatives on the same smaller disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open InnerProductSpace Set Metric MeasureTheory Filter Topology LocalGeometry FiniteGenus
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1
local notation "B" => ball (0 : Plane)

variable {F : E3 → E3 → ℝ} {S : Set E3} {l : ℝ} {x : E3}

theorem higher_normal_patch (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w)
    (hs : embedded_surface S) (hstat : massStationary F S)
    (hx : x ∈ S) (hx' : x ∈ ball (0 : E3) (1 / 2)) :
    ∃ (n : E3) (X N : Plane → E3) (Q : E3 →L[ℝ] Plane) (r R : ℝ)
      (h : Fin 2 → Fin 2 → Plane → E3),
      0 < r ∧ r < R ∧ X 0 = x ∧ normal_chart S x n X ∧ N 0 = n ∧
      (∀ y ∈ B R, ContDiffAt ℝ 2 X y) ∧ (∀ y ∈ B R, ContDiffAt ℝ 1 N y) ∧
      (∀ y ∈ B R, ‖N y‖ = 1) ∧ (∀ y ∈ B R, ∀ v, ⟪N y,D X y v⟫ = 0) ∧
      (∀ y ∈ B R, X y ∈ S ∩ ball 0 (1 / 2) ∧ Q (X y - x) = y ∧
        ∀ V ∈ 𝓝 y, X '' V ∈ 𝓝[S] (X y)) ∧
      (∀ i j, MemLp (h i j) 4 (volume.restrict (B r))) ∧
      ∀ i j, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
        (∫ y in B r, ψ y • h i j y) = -(∫ y in B r, D ψ y (e j) • D N y (e i)) := by
  obtain ⟨n,I,u,r,R,g,hr,hrR,hn,hi,_,hd₀,hX₀,hchart,hu,hX,hm,hg,hw⟩ :=
    higher_weak_graph hl hb hh hf hell hs hstat hx hx'
  let X := tangentGraph x I n u
  let G := fun w => ‖n - I w‖⁻¹ • (n - I w)
  let N := fun y => G (gradient u y)
  let L := fun j y => D G (gradient u y) (e j)
  let T := fun i k y =>
    ∑ j, (g i j k y • L j y + D (D u) y (e i) (e j) • D (L j) y (e k))
  obtain ⟨hν,_,hT⟩ := jo_weak_normal hrR (by norm_num : (1 : ℝ≥0∞) ≤ 4) hu hg hw hn hi
  refine ⟨n,X,N,I.toContinuousLinearMap.adjoint,r,R,T,hr,hrR,hX₀,hchart,?_,hX,?_,
    fun y hy => (hν y hy).1,?_,hm,fun i j => (hT i j).2.1,?_⟩
  · have hz : gradient u 0 = 0 := by simp [gradient,hd₀]
    simp [N,G,hz,hn]
  · have hne (w : Plane) : n - I w ≠ 0 := by
      have hh' : ⟪n,n - I w⟫ = 1 := by
        rw [inner_sub_right, hi, real_inner_self_eq_norm_sq, hn, one_pow, sub_zero]
      intro h
      rw [h,inner_zero_right] at hh'
      exact zero_ne_one hh'
    have hc : ContDiff ℝ 1 (fun w => n - I w) :=
      contDiff_const.sub I.toContinuousLinearMap.contDiff
    have hc' : ContDiff ℝ 1 G :=
      ((hc.norm ℝ hne).inv (fun w => norm_ne_zero_iff.mpr (hne w))).smul hc
    exact fun y hy => hc'.contDiffAt.comp y (jo_slope_contDiffAt (hu y hy))
  · intro y hy v
    unfold X
    rw [fderiv_tangentGraph_apply _ _ _ ((hu y hy).differentiableAt (by decide))]
    exact (hν y hy).2 v
  · exact fun i k ψ hψ hk ht => ((hT i k).2.2 ψ hψ hk ht).2

end RemovableSingularityLean.OneSidedCurvature
