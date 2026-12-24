/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandExceptional
import Mathlib.Tactic.Linarith

/-!
# Support of terminal effects on each moving count

§6. Outside the exceptional set both the full
terminal coefficient and the kernel before any final entry vanish.
The latter statement allows any partial mass at the endpoint.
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

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}

theorem band_terminal_support (hf : bandFrame S M δ i x p n s a)
    (hs : Function.support k ⊆ Icc (-1) 1) (hJ : 0 < J)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (he : x ∉ bandExceptional S W θ (δ (i+1)*M) J) :
    let L := δ (i+1)*M
    let T := bandLength L
    let g := scaledKernel k L J
    let b := fun y => a y x
    let m := fun y => bandMass W (p x) (n x) (b y)
    (∫ u, bandTerminal g θ s b m T u ∂biasMeasure) = 0 ∧
    ∀ (u : Bias) (q : ℝ), 0 ≤ q →
      let v := -log (((∑ y ∈ s with entryTime 0 (b y) u < T, m y) + q) * T ^ θ)
      v < L - J ∧ cumulative g v = 0 ∧ g v = 0 := by
  intro L T g b m
  have hh : exp (-L + 2 * J + θ * (1/20) * L) < ∑ y ∈ s with |b y| ≤ T/8, m y := by
    exact (lt_of_not_ge he).trans_eq (band_middle_mass hf W)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hc,_⟩ := hf
  have hm : ∀ y ∈ s, 0 < m y := fun y hy => hw _ (hc y hy).2.2.2
  refine ⟨?_,fun u _ hq => band_terminal_strict hs hJ hm hh u hq⟩
  have hz : bandTerminal g θ s b m T = fun _ => 0 :=
    funext (band_terminal_zero hs hJ hm hh)
  rw [hz,integral_zero]

end RemovableSingularityLean.Weights
