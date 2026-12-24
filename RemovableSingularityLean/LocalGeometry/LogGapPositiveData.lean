/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
public import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal

/-!
# Relative normality on every positive component

Use one regular equation near the base point even if pointwise
normality was supplied using different equations. On positive
components all relative differentials may be taken on the whole base.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {U : Set Space} {d : Space → Space} {ε : ℝ}
local notation "S" => gapPositive U d

/-- Local comparison data in the positive set, with unchanged smallness. -/
theorem gap_positive_data
    (hn : ∀ p ∈ U, ∃ f : Space → ℝ, defines_surface_at 2 f U p ∧
      ∀ v, fderiv ℝ f p v = 0 → ⟪d p, v⟫ = 0)
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖)
    (hb : ∀ y ∈ U, ‖d y‖ * (1 + gapTangentialCurvature U d y) +
      ‖gapTangentialGradient U (NormedSpace.normalize (d y)) (fun z => ‖d z‖) y‖ ≤ ε) :
    (∀ p ∈ S, ∃ f : Space → ℝ, defines_surface_at 2 f S p ∧
      ∀ᶠ y in 𝓝[S] p, ∀ v, fderiv ℝ f y v = 0 → ⟪d y, v⟫ = 0) ∧
    ∀ y ∈ S, ‖d y‖ * (1 + gapTangentialCurvature S d y) +
      ‖gapTangentialGradient S (NormedSpace.normalize (d y)) (fun z => ‖d z‖) y‖ ≤ ε := by
  have hU : embedded_surface U := fun p hp => (hn p hp).imp fun _ h => h.1
  let _ := locallyConnectedSpace_gap_surface hU
  constructor
  · intro p hp
    obtain ⟨f, hf, _⟩ := hn p hp.1
    refine ⟨f, ⟨hf.1, hf.2.1, ?_⟩, ?_⟩
    · filter_upwards [gapPositive_eventuallyEq hcomp hp, hf.2.2] with y he hy
      exact he.trans hy
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gap_local_normal_eventually hf)] with y hy hy' v hv
      obtain ⟨g, hg, ho⟩ := hn y hy.1
      have hf' := hy'.2.2.1
      exact ho v ((gap_surface_ker_iff hy.1 (f := f) (g := g)
        ⟨hf'.1.of_le (by norm_num), hf'.2⟩ ⟨hg.1.of_le (by norm_num), hg.2⟩ v).mp hv)
  · intro y hy
    have he := gapPositive_eventuallyEq hcomp hy
    simpa only [gapTangentialCurvature, gapTangentialGradient, gradientWithin,
      gapTangentialShape, fderivWithin_congr_set he] using hb y hy.1

end RemovableSingularityLean.LocalGeometry
