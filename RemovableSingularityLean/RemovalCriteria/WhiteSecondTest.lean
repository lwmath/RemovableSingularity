/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Flow

/-!
# Local comparison of second variations near a puncture

§1 and §3. Keep the actual flow and its energy on the whole
test window. The approximating field is allowed to change only inside a
prescribed neighborhood. Comparing the second derivatives on this common
window will permit cancellation of the overlap with a larger test.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Set Bundle
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N]

@[expose] def whiteSecondTest (G : (x : N) → TangentSpace I₃ x → ℝ)
    (S W : Set N) (P : (x : N) → TangentSpace I₃ x) (a : ℝ) : Prop :=
  ∃ (δ : ℝ) (Φ : ℝ → N → N) (e d : ℝ → ℝ), 0 < δ ∧ Φ 0 = id ∧
    (∀ x, IsMIntegralCurveOn (fun t => Φ t x) P (Ioo (-δ) δ)) ∧
    (∀ t ∈ Ioo (-δ) δ, has_energy G (Φ t '' S) W (e t)) ∧
    (∀ᶠ t in 𝓝 0, HasDerivAt e (d t) t) ∧ HasDerivAt d a 0

@[expose] def whiteApproximation (G : (x : N) → TangentSpace I₃ x → ℝ)
    (S V : Set N) (p : N) : Prop :=
  ∀ P : (x : N) → TangentSpace I₃ x,
    ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (P x)) →
    ∀ W : Set N, IsOpen W → IsCompact (closure W) → closure W ⊆ V →
      closure {x | P x ≠ 0} ⊆ W → ∀ D ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε →
      ∃ (Q : (x : N) → TangentSpace I₃ x) (a b : ℝ),
        ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Q x)) ∧
        closure {x | Q x ≠ 0} ⊆ W ∧ (∀ᶠ x in 𝓝 p, Q x = 0) ∧
        (∀ x ∉ D, Q x = P x) ∧ whiteSecondTest G S W P a ∧
        whiteSecondTest G S W Q b ∧ b < a + ε

end RemovableSingularityLean.RemovalCriteria
