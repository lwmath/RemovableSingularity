/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonBoundaryData
import RemovableSingularityLean.RemovalCriteria.ComparisonFrames
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.NormNum

/-!
# A single threshold for the strong comparison solutions

§3. First fix the integrand and the error tolerance. Compactness
of the frames gives one neighborhood of zero in the product of the boundary
extension space and the scale line. No global selection of frames is used.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Metric Topology
open scoped ENNReal RealInnerProductSpace

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "Frame" => (Plane →L[ℝ] E3)
local notation "L" => Lp ℝ 4 diskVolume

local notation "Data" => (C(K, ℝ) × C(K, Plane) × (Fin 2 → Fin 2 → L))
local notation "Axes" => (E3 × Frame)

theorem comparison_uniform (hdir : diskDirichletL4) {F : E3 → E3 → ℝ} {l ε : ℝ}
    (hF : ∀ n : E3, ‖n‖ = 1 → ContDiffAt ℝ 3 (Function.uncurry F) (0, n))
    (hl : 0 < l) (hell : ∀ n : E3, ‖n‖ = 1 → ∀ z, ⟪n, z⟫ = 0 →
      l * ‖z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F 0)) n z z) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n : E3) (i : Plane →ₗᵢ[ℝ] E3), ‖n‖ = 1 → (∀ y, ⟪n, i y⟫ = 0) →
      ∀ h : ℝ, |h| < δ → ∀ (v : C(K, ℝ)) (p : C(K, Plane)) (w : Fin 2 → Fin 2 → L),
        diskJet v p w → ‖v‖ < δ → ‖p‖ < δ → ‖w‖ < δ →
          diskSmallFamily F ε h n i.toContinuousLinearMap v p := by
  let R := fun (q : Data × ℝ) (r : Axes) => diskJet q.1.1 q.1.2.1 q.1.2.2 →
    diskSmallFamily F ε q.2 r.1 r.2 q.1.1 q.1.2.1
  have hh := comparison_frames.eventually_forall_of_forall_eventually (x₀ := (0, 0)) (P := R)
    (by
      rintro ⟨n, j⟩ ⟨hn, i, hi, ho⟩
      change j = i.toContinuousLinearMap at hi
      subst j
      exact comparison_boundary_data hdir hn ho (hF n hn) hl (hell n hn) hε)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨δ, hδ, ?_⟩
  intro n i hn ho t ht v p w hj hv hp hw
  have he : dist (((v,p,w),t) : Data × ℝ) (0, 0) < δ := by
    change dist (((v,p,w),t) : Data × ℝ) 0 < δ
    simpa only [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs] using
      And.intro (And.intro hv (And.intro hp hw)) ht
  exact h he (n, i.toContinuousLinearMap) ⟨hn, i, rfl, ho⟩ hj

end RemovableSingularityLean.RemovalCriteria
