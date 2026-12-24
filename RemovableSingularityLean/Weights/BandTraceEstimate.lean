/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTraceSum
public import RemovableSingularityLean.Weights.BandLabelResidual
import Mathlib.Tactic.Ring

/-!
# Passing from the coefficient bound to the full product contraction
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {F : E3 → E3 → ℝ} {ν : E3} {e A : Fin 2 → E3} {W : E3 → ℝ}
  {k : ℝ → ℝ} {θ J L : ℝ}

private theorem trace_error {t a b q r v u w D η : ℝ}
    (ht : t = a + b * q - r + v) (hv : |v - u + w| ≤ D) (hr : |r| ≤ η) :
    |t - a - b * q + w - u| ≤ D + η := by
  rw [ht,show a + b*q - r + v - a - b*q + w - u = v - u + w - r by ring]
  exact (abs_sub _ _).trans (add_le_add hv hr)

theorem band_trace_estimate (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) (hn : ‖ν‖ = 1)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪ν,e i⟫ = 0)
    (hf : bandFrame S M δ i x p n s a) (hx : 0 < ‖x‖)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hk : Continuous k) (hi : Integrable k) (hs : Function.support k ⊆ Iic L)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (hT : 0 < T) (hk0 : ∀ v, 0 ≤ k v)
    (A : Fin 2 → E3) (B : ℝ → Fin 2 → E3) {η U w D : ℝ} (hη : 0 ≤ η) :
    let c := bandLabelAverage s W p n a k θ T
    let h := bandHeight p a
    let P := joP F (x,ν)
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let m := fun y => bandMass W (p x) (n x) (a y x)
    let av := fun V : ℝ → ℝ => ∫ u, bandA k θ s 0 (fun y => a y x) m T V u ∂biasMeasure
    (∀ y ∈ s, y ≠ 0 → |bandHeightResidual F x ν e A (h y) (B y)| ≤ η) →
    |(∑ y ∈ s with y ≠ 0, -P (Y y) (bandRaise x (fderiv ℝ (c y) x))) - U + w| ≤ D →
    |(∑ y ∈ s with y ≠ 0, bandProductTrace F x ν e A (h y) (c y) (B y)) -
      av (fun y => P (Y y) (Y y)) - av (fun _ => 1) * (‖x‖^2 * joQ F (x,ν) e A) +
      w - U| ≤ D + η := by
  intro c h P Y m av hr hv
  have H := band_trace_sum hg hh hn he ht hf hx hw hk hi hs hone hθ hT hk0 A B
  exact trace_error H hv (band_label_residual hf hw hk hi hs hone hθ hT hk0 hη hr)

end RemovableSingularityLean.Weights
