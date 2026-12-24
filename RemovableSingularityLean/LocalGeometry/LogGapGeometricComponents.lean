/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapNormalEnergy
public import RemovableSingularityLean.LocalGeometry.LogGapNormalIntegrable
public import RemovableSingularityLean.LocalGeometry.LogGapPositiveData

/-!
# The full geometric energy, including coincident components

§2. The curvature on a zero component is computed from a
regular equation on the base. Its contribution is nonnegative. Only
the logarithmic gradient is extended by zero.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {U : Set Space} {d : Space → Space}
local notation "S" => gapPositive U d

/-- The selected local normal gives the same density as every other
regular choice. This yields integrability without a global orientation. -/
theorem integrableOn_gapGeometricEnergy {K : ℝ≥0} {φ : Space → ℝ}
    (hU : embedded_surface U) (hφ : LipschitzOnWith K φ U)
    (hc : HasCompactSupport (U.domRestrict φ)) :
    IntegrableOn (gapGeometricEnergy U φ) U (surfaceMeasure Space) :=
  integrableOn_gap_of_local_normal hU hφ hc
    (fun _ hy _ hf => gapGeometricEnergy_eq_localNormal hy hf φ)
    (fun _ hy he => gapGeometricEnergy_eq_zero hy he)

/-- On every positive component the local normal in the cutoff energy
can be replaced with the normalized displacement. -/
theorem gapGeometricEnergy_positive {φ : Space → ℝ}
    (hn : ∀ p ∈ U, ∃ f : Space → ℝ, defines_surface_at 2 f U p ∧
      ∀ v, fderiv ℝ f p v = 0 → ⟪d p, v⟫ = 0)
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖)
    (hd : ContinuousOn d U) :
    EqOn (gapGeometricEnergy U φ) (gapCutoffEnergy S d φ) S := by
  have hU : embedded_surface U := fun p hp => (hn p hp).imp fun _ h => h.1
  let _ := locallyConnectedSpace_gap_surface hU
  intro y hy
  rw [gapCutoffEnergy_gapPositive hcomp hy]
  have hp : 0 < ‖d y‖ := hy.2
  have hcy := hd y hy.1
  have hc : ContinuousWithinAt (NormedSpace.normalize ∘ d) U y :=
    (hcy.norm.inv₀ hp.ne').smul hcy
  refine gapGeometricEnergy_eq_cutoff hU hy.1 hc ?_ φ
  filter_upwards [self_mem_nhdsWithin, hcy.norm.eventually (lt_mem_nhds hp)] with z hz hpz
  obtain ⟨f, hf, ho⟩ := hn z hz
  refine ⟨NormedSpace.norm_normalize (norm_pos_iff.mp hpz), f,
    ⟨hf.1.of_le (by norm_num), hf.2⟩, ?_⟩
  intro v hv
  rw [NormedSpace.normalize, real_inner_smul_left, ho v hv, mul_zero]

/-- Extend a positive-locus estimate using the actual base curvature
and cutoff gradient on the full comparison domain. -/
theorem gap_geometric_components {K : ℝ≥0} {C : ℝ} {φ : Space → ℝ}
    (hn : ∀ p ∈ U, ∃ f : Space → ℝ, defines_surface_at 2 f U p ∧
      ∀ v, fderiv ℝ f p v = 0 → ⟪d p, v⟫ = 0)
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖)
    (hd : ContinuousOn d U) (hC : 0 ≤ C) (hφ : LipschitzOnWith K φ U)
    (hc : HasCompactSupport (U.domRestrict φ))
    (hpos : LipschitzOnWith K φ S → HasCompactSupport ((S).domRestrict φ) →
      IntegrableOn (gapLogEnergy S d φ) S (surfaceMeasure Space) ∧
        (∫ y in S, gapLogEnergy S d φ y ∂surfaceMeasure Space) ≤
          C * ∫ y in S, gapCutoffEnergy S d φ y ∂surfaceMeasure Space) :
    IntegrableOn (gapGeometricEnergy U φ) U (surfaceMeasure Space) ∧
    IntegrableOn ((S).indicator (gapLogEnergy S d φ)) U (surfaceMeasure Space) ∧
    (∫ y in U, (S).indicator (gapLogEnergy S d φ) y ∂surfaceMeasure Space) ≤
      C * ∫ y in U, gapGeometricEnergy U φ y ∂surfaceMeasure Space := by
  have hU : embedded_surface U := fun p hp => (hn p hp).imp fun _ h => h.1
  let _ := locallyConnectedSpace_gap_surface hU
  have hI := integrableOn_gapGeometricEnergy hU hφ hc
  exact ⟨hI, gap_component_integral_le (measurableSet_gap_surface hU) hcomp hC hφ hc hpos hI
    (gapGeometricEnergy_positive hn hcomp hd) (fun y _ => gapGeometricEnergy_nonneg U φ y)⟩

end RemovableSingularityLean.LocalGeometry
