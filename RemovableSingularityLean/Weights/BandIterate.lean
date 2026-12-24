/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRegular
public import RemovableSingularityLean.Weights.BandExponent
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# The sequence of weights and its initial regularity

§6. The value used
at the next step is the normalized update on the strict core.
All geometric conclusions concern the respective count domains.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {k : ℝ → ℝ} {J α ε c : ℝ}

@[expose] noncomputable def bandIterate (S : Set E3) (α ε M : ℝ)
    (δ : ℕ → ℝ) (k : ℝ → ℝ) (J c : ℝ) : ℕ → E3 → ℝ
  | 0 => initialWeight S α ε M
  | i+1 =>
    let W := bandIterate S α ε M δ k J c i
    countWeight (countCore S M δ (i+1)) W
      (countPhi S W k (bandExponent α c i) (δ (i+1)*M) J) c

theorem band_initial_regular (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set E3) (α ε M : ℝ) (δ : ℕ → ℝ) :
    bandRegular X S (countDomain S M δ 0) (initialWeight S α ε M) := by
  intro p z hp _ hz
  have hr : 0 < ‖p z‖ := hz.1.2.1
  have hn := hp.norm ℝ (norm_pos_iff.mp hr)
  have hl : ContDiffAt ℝ 1 (fun w => logRadius (p w)) z := (hn.log hr.ne').neg
  have hf : ContDiffAt ℝ 1 (fun w => 1 + (logRadius (p w) - M)^2) z :=
    contDiffAt_const.add ((hl.sub contDiffAt_const).pow 2)
  have hq : ContDiffAt ℝ 1 (fun w => initialProfile ε M (p w)) z :=
    (contDiffAt_const.mul (hf.sqrt (by positivity))).exp
  exact (contDiffAt_const.mul (hn.rpow_const_of_ne hr.ne')).mul hq

theorem band_initial_pos {M : ℝ} (h : 0 < initialMass S α ε M)
    (δ : ℕ → ℝ) (y : E3) (hy : y ∈ countDomain S M δ 0) : 0 < initialWeight S α ε M y :=
  mul_pos (mul_pos (inv_pos.mpr h) (rpow_pos_of_pos hy.1.2.1 _)) (exp_pos _)

end RemovableSingularityLean.Weights
