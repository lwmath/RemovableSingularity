/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeD
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Positivity

/-!
# Localizing the weighted defect integral

Pass from the real energy inequality to nonnegative integrals. The
cutoff and its tangential derivative vanish outside the outer region.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}
open scoped ENNReal
local notation "E" => ENNReal.ofReal

theorem tube_q_integral {K V : Set E3} {u h H f d : E3 → ℝ} {β C : ℝ}
    (hs : embedded_surface S) (hk : MeasurableSet K) (hv : MeasurableSet V) (hC : 0 < C)
    (hu : ∀ x ∈ S ∩ K, u x ^ 2 = H x ^ (-β))
    (hz : ∀ x ∈ S, x ∉ V → u x = 0 ∧ gapBaseGradient S u x = 0) :
    let G := fun y => u y ^ 2 * d y ^ 2
    let R := fun y => (u y ^ 2 + ‖gapBaseGradient S u y‖ ^ 2) * (f y ^ 2 + h y ^ 2)
    IntegrableOn G S μ → IntegrableOn R S μ →
    (∫ y in S, G y ∂μ) ≤ C * (∫ y in S, R y ∂μ) →
    (∫⁻ y in S ∩ K, E (H y ^ (-β) * d y ^ 2) ∂μ) ≤
      E C * ∫⁻ y in S ∩ V, E (R y) ∂μ := by
  intro G R hi hj h
  have hm := measurableSet_gap_surface hs
  have h₁ : (∫⁻ y in S ∩ K, E (H y ^ (-β) * d y ^ 2) ∂μ) ≤
      ∫⁻ y in S, E (G y) ∂μ := by
    refine le_trans ?_ (lintegral_mono_set (inter_subset_left (s := S) (t := K)))
    refine setLIntegral_mono' (hm.inter hk) fun x hx => ?_
    simp only [G,hu x hx,le_refl]
  have h₂ : (∫⁻ y in S, E (R y) ∂μ) ≤ ∫⁻ y in S ∩ V, E (R y) ∂μ := by
    rw [inter_comm S V,← Measure.restrict_restrict hv,← lintegral_indicator hv]
    refine setLIntegral_mono' hm fun x hx => ?_
    by_cases hx' : x ∈ V
    · exact le_of_eq (indicator_of_mem hx' (fun y => E (R y))).symm
    simp [R,(hz x hx hx').1,(hz x hx hx').2]
  refine h₁.trans (le_trans ?_ (mul_le_mul_right h₂ _))
  have hg : ∀ᵐ y ∂(μ).restrict S, 0 ≤ G y := Eventually.of_forall fun y => by unfold G; positivity
  have hr : ∀ᵐ y ∂(μ).restrict S, 0 ≤ R y := Eventually.of_forall fun y => by unfold R; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hg,← ofReal_integral_eq_lintegral_ofReal hj hr,
    ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal h

end RemovableSingularityLean.OneSidedCurvature
