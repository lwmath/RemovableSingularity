/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonBoundaryData
import Mathlib.Tactic.NormNum

/-!
# Classical linear inputs at the circular boundary

The two separate propositions are EXT-D2 v1 and SCH-D2 v1 in
docs/CLASSICAL-INPUTS.md. Both use the same angular parametrization.
The extension premise asks for small jets only. The Schauder premise
uses the actual angular regularity of the trace independently.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Metric Topology
open scoped ENNReal

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "L" => Lp ℝ 4 diskVolume
local notation "e₂" => EuclideanSpace.basisFun (Fin 2) ℝ

@[expose] noncomputable def diskRim (w : Circle) : K :=
  ⟨Complex.orthonormalBasisOneI.repr w.val, mem_closedBall_zero_iff.mpr (by simp)⟩

@[expose] def diskAngular (a : Circle → ℝ) (η : ℝ) : Prop :=
  (∀ w, |a w| ≤ η) ∧
  let b := fun t => a (Circle.exp t)
  ContDiff ℝ 2 b ∧ (∀ t, |deriv b t| ≤ η ∧ |deriv (deriv b) t| ≤ η) ∧
  ∀ t s : ℝ, |deriv (deriv b) s - deriv (deriv b) t| ≤ η * |s - t| ^ (1 / 4 : ℝ)

@[expose] def diskExtension : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η > 0, ∀ a : Circle → ℝ, Continuous a → diskAngular a η →
    ∃ (v : C(K, ℝ)) (p : C(K, Plane)) (w : Fin 2 → Fin 2 → L),
      diskJet v p w ∧ ‖v‖ < δ ∧ ‖p‖ < δ ∧ ‖w‖ < δ ∧ (∀ z, v (diskRim z) = a z) ∧
        ∀ y z : K, ‖p y - p z‖ ≤ Real.sqrt (dist y z)

@[expose] def diskSchauder : Prop :=
  ∀ l M : ℝ, 0 < l → 0 < M → ∃ C > 0, ∀ ε : ℝ, 0 < ε →
    ∀ (A : K → Fin 2 → Fin 2 → ℝ) (f : K → ℝ),
    (∀ y j k, A y j k = A y k j) →
    (∀ y (z : Plane), l * ‖z‖ ^ 2 ≤ ∑ j, ∑ k, A y j k * z j * z k) →
    (∀ y j k, |A y j k| ≤ M) →
    (∀ y z j k, |A y j k - A z j k| ≤ M * Real.sqrt (dist y z)) →
    (∀ y, |f y| ≤ ε) → (∀ y z, |f y - f z| ≤ ε * Real.sqrt (dist y z)) →
    ∀ (a : Circle → ℝ) (t : ℝ) (u : C(K, ℝ)) (g : C(K, Plane)) (W : Fin 2 → Fin 2 → L),
    Continuous a → diskAngular a ε → (∀ w, u (diskRim w) = a w + t) →
    (∀ y : K, |u y - t| ≤ ε) → diskJet u g W →
    (∀ᵐ y ∂diskVolume, (∑ j, ∑ k, A y j k * W j k y) = f y) →
    ∀ y : K, ‖y.val‖ < 1 →
      let H := fderiv ℝ (fderiv ℝ (diskValue u)) y.val
      ContDiffAt ℝ 2 (diskValue u) y.val ∧ ‖H‖ ≤ C * ε ∧
      (∑ j, ∑ k, A y j k * H (e₂ j) (e₂ k)) = f y

end RemovableSingularityLean.RemovalCriteria
