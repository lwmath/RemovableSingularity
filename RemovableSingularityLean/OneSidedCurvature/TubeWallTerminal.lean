/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallExclude
public import RemovableSingularityLean.OneSidedCurvature.HigherStableInverse
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Low points cannot survive the last restriction

§4. The inverse moment already contains curvature
selection and higher integrability. Apply it on the remainder
itself and use the same intrinsic ball for both lower bounds.
Choose the inverse exponent before the mass power or the margins.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "B" => ball (0 : E3) 1

theorem tube_wall_terminal {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ η : ℝ, 0 < η ∧ ∀ {p b C : ℝ}, 0 < b → 0 < C → 2 * max 1 (b / η) < p / 2 - b →
    ∀ {K U : Set E3} {d : ℝ}, IsCompact K → IsOpen U → K ⊆ U ∩ ball 0 (1 / 4) →
    U ⊆ closedBall 0 (1 / 2) → d ∈ Ioc (0 : ℝ) 1 →
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ {S : Set E3} {h : E3 → ℝ} {τ : ℝ},
      embedded_surface S → stationary F S U → proper_in S U → stable F S U →
      (∀ V : Set E3, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ V) ∧
          ∀ y ∈ S ∩ V, euclideanUnitNormal S y (N y)) →
      (∀ z ∈ U, DifferentiableAt ℝ h z ∧ ‖fderiv ℝ h z‖ ≤ 2) →
      (∀ x ∈ S, 0 < h x) → τ ∈ Ioc (0 : ℝ) ε → μ S ≤ E (τ ^ (-b)) →
      (∫⁻ y in S, E ((h y + τ) ^ (-p)) ∂μ) ≤ E (C * τ ^ (-(p / 2)) * τ ^ (-b)) →
      ∀ x ∈ S, closedBall x d ⊆ K → τ < h x := by
  obtain ⟨η₀,h₀,_,h⟩ := higher_inverse_of_stable hl hb hh hf hell
  obtain ⟨η,hη,hη'⟩ := exists_between h₀
  refine ⟨η,hη,?_⟩
  intro p b C hb' hC hp K U d hk ho hku hu hd
  obtain ⟨A,hA,hbound⟩ := h η ⟨hη,hη'⟩ hk ho hku hu hd.1
  obtain ⟨ε,hε,hex⟩ := tube_wall_exclude hb' hη hA hC hp
  refine ⟨ε,hε,?_⟩
  intro S h τ hs hstat hproper hstable hor hgrad hpos hτ hμ hm x hx hxk
  have hsub : K ⊆ U := hku.trans inter_subset_left
  have hcomp := hproper.isCompact_inter hk hsub
  have hc : ContinuousOn h S := fun y hy =>
    (hgrad y (hproper.1 hy)).1.continuousAt.continuousWithinAt
  refine hex hs hx hcomp inter_subset_left hd hτ hc hpos ?_ ?_ hm
  · intro y hy hyx
    have hy' := mem_closedBall.mpr hyx
    have hj (z) (hz : z ∈ closedBall x d) := hgrad z (hsub (hxk hz))
    have hdiff := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hj z hz).1) (fun z hz => (hj z hz).2)
      (mem_closedBall_self hd.1.le) hy'
    rw [Real.norm_eq_abs,← dist_eq_norm] at hdiff
    exact ⟨⟨hy,hxk hy'⟩,by linarith only [(le_abs_self _).trans hdiff]⟩
  · refine (hbound hs hstat hproper inter_subset_right hstable hor).trans ?_
    rw [ENNReal.ofReal_mul hA.le]
    exact mul_le_mul_right ((measure_mono inter_subset_left).trans hμ) _


end RemovableSingularityLean.OneSidedCurvature
