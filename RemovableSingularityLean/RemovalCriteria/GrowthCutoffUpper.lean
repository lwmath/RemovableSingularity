/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthCutoffBound
public import RemovableSingularityLean.RemovalCriteria.GrowthAnnulusArea
public import RemovableSingularityLean.RemovalCriteria.GrowthIntegrable
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Integral cost of the dyadic test

§3. The moving part of the bound is exactly a constant
times the dyadic weight. The remaining term involves only the fixed
window area and the outer scale.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

local notation "B" => ball (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)} : Set E3)

theorem growth_cutoff_upper {S W : Set E3} {ζ : E3 → ℝ} {D ρ s : ℝ} {j : ℕ}
    (hS : embedded_surface S) (hp : proper_in S P₀)
    (hW : IsOpen W) (hw : W ⊆ P₀) (hμ : μ (S ∩ W) < ⊤)
    (hj : growthAnnulus j ⊆ W) (hD : 0 < D) (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hk : HasCompactSupport ζ) (ht : tsupport ζ ⊆ W)
    (hζ : ContDiff ℝ 1 ζ) (hz : ∀ x, |ζ x| ≤ 1)
    (hi : ∀ x ∈ growthAnnulus j, ‖fderiv ℝ ζ x‖ ≤ D / growthRadius j)
    (hm : ∀ x ∉ growthAnnulus j, ‖x‖ ≤ ρ → fderiv ℝ ζ x = 0)
    (ho : ∀ x, ρ < ‖x‖ → ‖fderiv ℝ ζ x‖ ≤ D / (2 * ρ)) :
    let M := S ∩ W
    let A := D ^ 2 + 2 * D
    (∫ x in M, ‖x‖ ^ s * ‖gapBaseGradient S ζ x‖ ^ 2 ∂μ) +
      (∫ x in M, ‖x‖ ^ s * ζ x ^ 2 ∂μ) +
      (∫ x in M, ‖x‖ ^ (s - 1) * |ζ x| * ‖gapBaseGradient S ζ x‖ ∂μ) ≤
    (1 + A / ρ ^ 2) * (surfaceMeasure E3).real M + A * dyadicWeight (growthArea S) s j := by
  intro M A
  have hM : MeasurableSet M := (measurableSet_gap_surface hS).inter hW.measurableSet
  have hA : MeasurableSet (growthAnnulus j) :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have it := growth_integrable hS hp hW hw hμ hζ hk ht
  have hg := (it s).2.2.1
  have hu := (it s).1
  have hh := (it (s - 1)).2.2.2
  let c := A * growthRadius j ^ (s - 2)
  have h₁ := integrableOn_const (C := 1 + A / ρ ^ 2) hμ.ne
  have h₂ := (integrableOn_const (C := c) hμ.ne).integrable.indicator hA
  have H := integral_mono_ae ((hg.add hu).add hh) (h₁.add h₂)
    ((ae_restrict_mem hM).mono fun x hx => growth_cutoff_bound hS hD hρ hs hζ hz hi hm ho
      hx.1 (mem_ball_zero_iff.mp (hp.1 hx.1).1).le)
  rw [integral_add' (hg.add hu) hh,integral_add' hg hu,integral_add' h₁ h₂,
    setIntegral_const,setIntegral_indicator hA,setIntegral_const,smul_eq_mul,smul_eq_mul] at H
  refine H.trans ?_
  rw [mul_comm _ (1 + A / ρ ^ 2),growth_area_eq,← mul_assoc A]
  have heq : S ∩ W ∩ growthAnnulus j = S ∩ growthAnnulus j := by
    rw [inter_assoc,inter_eq_self_of_subset_right hj]
  rw [heq,mul_comm _ c]

end RemovableSingularityLean.RemovalCriteria
