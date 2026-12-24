/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeQIntegral
public import RemovableSingularityLean.OneSidedCurvature.TubeMarginCutoff
import RemovableSingularityLean.OneSidedCurvature.TubeQTest
import RemovableSingularityLean.OneSidedCurvature.TubeQPower
import RemovableSingularityLean.OneSidedCurvature.TubeYoung
import RemovableSingularityLean.OneSidedCurvature.HigherAbsorb
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-!
# The weighted defect bound from the unweighted comparison

§4. Choose the coefficient of K₄ before the absorption
parameter. The cost of the weighted tilt term is arbitrarily small.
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

theorem tube_q_bound {p C : ℝ} (hp : 0 < p) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ {θ : ℝ}, 0 < θ → ∃ A : ℝ, 0 < A ∧
    ∀ {η r : ℝ} {S U V₁ V₂ : Set E3} {h H f d : E3 → ℝ},
      let I := fun x => H x ^ (-p) * (f x / H x) ^ (2 + η)
      let T := fun x => H x ^ (-(p + η) - 2) * f x ^ 4
      η ∈ Ioo (0 : ℝ) 1 → r ∈ Ioc (0 : ℝ) 1 →
      embedded_surface S → proper_in S U → IsOpen V₁ → IsOpen V₂ →
      IsCompact (closure V₁) → cthickening r V₁ ⊆ V₂ → V₂ ⊆ U →
      (∀ x ∈ S, H x ∈ Ioc (0 : ℝ) 1) → (∀ x ∈ S, h x ∈ Icc 0 (H x)) →
      (∀ x ∈ S, ContDiffAt ℝ 1 H x) → ContinuousOn f S →
      (∀ x ∈ S, f x ∈ Icc (0 : ℝ) 1) → (∀ x ∈ S, ‖gapBaseGradient S H x‖ ≤ 2 * f x) →
      (∀ u : E3 → ℝ, HasCompactSupport (S.domRestrict u) → (∃ L, LipschitzOnWith L u S) →
        let G := fun y => u y ^ 2 * d y ^ 2
        let R := fun y => (u y ^ 2 + ‖gapBaseGradient S u y‖ ^ 2) * (f y ^ 2 + h y ^ 2)
        IntegrableOn G S μ ∧ IntegrableOn R S μ ∧
          (∫ y in S, G y ∂μ) ≤ C * (∫ y in S, R y ∂μ)) →
      (∫⁻ y in S ∩ V₁, E (H y ^ (-(p + η)) * d y ^ 2) ∂μ) ≤
        E c * (∫⁻ y in S ∩ V₂, E (T y) ∂μ) +
        E θ * (∫⁻ y in S ∩ V₂, E (I y) ∂μ) +
        E (A / r ^ 3) * (∫⁻ y in S ∩ U, E (H y ^ (-p)) ∂μ) := by
  obtain ⟨L,hL,hcut⟩ := tube_margin_cutoff
  obtain ⟨c,B₀,hc,hB,hpow⟩ := tube_q_power hp hL hC
  refine ⟨c,hc,?_⟩
  intro θ hθ
  obtain ⟨A,hA,hyoung⟩ := tube_young hp hB hθ
  refine ⟨A,hA,?_⟩
  intro η r S U V₁ V₂ h H f d I T hη hr hs hpr ho₁ ho₂ hk ht hv hH hh hreg hcf hf hg hD
  obtain ⟨χ,hχ,hkχ,htχ,hn,h₁,hl⟩ := hcut hk hr.1 (by rwa [cthickening_closure] : cthickening r (closure V₁) ⊆ V₂)
  obtain ⟨u,hku,hlu,hu,hz,hub⟩ := tube_q_test hs hpr hv hχ hkχ htχ hn h₁ hl
    (fun x hx => (hH x hx).1) hreg hg (add_pos hp hη.1)
  obtain ⟨hi,hj,he⟩ := hD u hku hlu
  refine (tube_q_integral (h := h) (d := d) (f := f) (H := H) hs ho₁.measurableSet
    ho₂.measurableSet hC (fun x hx => hu x ⟨hx.1,subset_closure hx.2⟩) hz hi hj he).trans ?_
  let Y := fun x => H x ^ (-(p + η)) * (f x ^ 2 + H x ^ 2)
  have hm := (measurableSet_gap_surface hs).inter ho₂.measurableSet
  have hcont : ContinuousOn H (S ∩ V₂) := fun x hx => (hreg x hx.1).continuousAt.continuousWithinAt
  have hcY : ContinuousOn Y (S ∩ V₂) :=
    (hcont.rpow_const (fun x hx => Or.inl (hH x hx.1).1.ne')).mul
      (((hcf.mono inter_subset_left).pow 2).add (hcont.pow 2))
  have hcM := hcont.rpow_const (p := -p) (fun x hx => Or.inl (hH x hx.1).1.ne')
  have hrp := hr.1
  rw [add_assoc]
  refine le_trans (higher_lintegral_split (f := T) hm hC.le hc.le
    (by positivity : 0 ≤ B₀ / r ^ 2) (hcY.aemeasurable hm) ?_) ?_
  · intro x hx
    obtain ⟨hu₁,hu₂,hg'⟩ := hub x hx.1
    exact hpow hr hη (hH x hx.1).1 (hf x hx.1).1 (hh x hx.1).1 (hh x hx.1).2
      hu₁ hu₂ (norm_nonneg _) hg'
  refine add_le_add (le_refl _) (le_trans ?_ (add_le_add (le_refl _)
    (mul_le_mul_right (lintegral_mono_set (inter_subset_inter_right S hv)) _)))
  exact higher_lintegral_split hm (by positivity) hθ.le (by positivity)
    (hcM.aemeasurable hm) (fun x hx => hyoung hr hη (hH x hx.1) (hf x hx.1))

end RemovableSingularityLean.OneSidedCurvature
