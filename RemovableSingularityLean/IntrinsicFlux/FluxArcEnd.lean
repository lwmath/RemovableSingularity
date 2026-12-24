/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenSum
public import RemovableSingularityLean.IntrinsicFlux.FluxOpenEnds
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelFans

/-!
# Labels of the two ends of an oriented arc

§5. The seam uses the same representative π in
both directions. At a cut, the oriented derivative decides whether
the label is initial or terminal.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- An endpoint label, with true indicating the initial end. The variable u
is the oriented angle before normalization of the seam. -/
@[expose] def FluxArcEnd (S : Set E3) (s : E3 → ℝ) (A : Q → E3 × E3)
    (T : ℝ → ℝ) (ε l r : ℝ) (start : Bool) (u : ℝ) (x : E3) : Prop :=
  let τ := fluxClosedStop T
  let θ := ε*u
  2*l < r ∧ s x = r ∧
  ((u = (if start then -π else π) ∧ r < l + τ π ∧ x = (A (r-l,π)).1 ∧
      x ∉ fluxInterface S s) ∨
    (θ ∈ Ioo (-π) π ∧ l + τ θ = r ∧ x = (A (τ θ,θ)).1 ∧
      x ∈ fluxInterface S s ∧ ¬ fluxVertex S s x ∧ ContDiffAt ℝ 1 τ θ ∧
      (if start then 0 < ε * deriv τ θ else ε * deriv τ θ < 0)))

end RemovableSingularityLean.IntrinsicFlux
