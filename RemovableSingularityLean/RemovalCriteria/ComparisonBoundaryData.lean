/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonStrong
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.NormNum

/-!
# Small strong solutions for arbitrary compatible boundary data

Treat the three components of the extension jet as independent Banach
parameters in the implicit function theorem. Restrict to actual jets only
when asserting the differential equation.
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

@[expose] def diskSmallFamily (F : E3 → E3 → ℝ) (ε h : ℝ) (n : E3) (i : Frame)
    (v : C(K, ℝ)) (p : C(K, Plane)) : Prop :=
  ∃ (u : ℝ → C(K, ℝ)) (g : ℝ → C(K, Plane)) (W : ℝ → Fin 2 → Fin 2 → L),
    ∀ t : ℝ, |t| ≤ 1 →
      let U := u t + ContinuousMap.const K t
      ‖u t‖ < ε ∧ ‖g t‖ < ε ∧ (∀ j k, ‖W t j k‖ < ε) ∧
      (∃ d, HasDerivAt u d t ∧ ‖d‖ < ε) ∧ (∃ d, HasDerivAt g d t ∧ ‖d‖ < ε) ∧
      (∀ y : K, ‖y.val‖ = 1 → U y = v y + t) ∧
      (∀ y z : K, ‖g t y - g t z‖ ≤ ε * Real.sqrt (dist y z) + ‖p y - p z‖) ∧
      diskStrong F h n i U (g t) (W t)

theorem comparison_boundary_data (hdir : diskDirichletL4) {F : E3 → E3 → ℝ}
    {n : E3} {i : Plane →ₗᵢ[ℝ] E3} {l ε : ℝ}
    (hn : ‖n‖ = 1) (ho : ∀ y, ⟪n, i y⟫ = 0)
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (0, n)) (hl : 0 < l)
    (hell : ∀ z, ⟪n, z⟫ = 0 → l * ‖z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F 0)) n z z)
    (hε : 0 < ε) :
    ∀ᶠ q : (Data × ℝ) × Axes in 𝓝 ((0, 0), (n, i.toContinuousLinearMap)),
      diskJet q.1.1.1 q.1.1.2.1 q.1.1.2.2 →
        diskSmallFamily F ε q.1.2 q.2.1 q.2.2 q.1.1.1 q.1.1.2.1 := by
  let a : Axes × Data := ((n, i.toContinuousLinearMap), 0)
  have hw (j k : Fin 2) : ContDiffAt ℝ 1 (fun x : Axes × Data => x.2.2.2 j k) a :=
    (contDiff_apply_apply ℝ (E := L) j k).contDiffAt.comp a contDiffAt_snd.snd.snd
  obtain ⟨u, g, W, _, _, _, _, hs⟩ :=
    comparison_strong_family (a := a) (F := F) hdir contDiffAt_fst.fst contDiffAt_fst.snd
      contDiffAt_snd.fst contDiffAt_snd.snd.fst hw rfl rfl (fun _ _ => rfl) hn rfl ho hF hl hell
  let R := fun q : (Data × ℝ) × Axes => ((q.2, q.1.1), q.1.2)
  have hc : Continuous R :=
    (continuous_snd.prodMk continuous_fst.fst).prodMk continuous_fst.snd
  filter_upwards [(hc.tendsto ((0,0), (n, i.toContinuousLinearMap))).eventually
    (hs ε hε)] with q hq hjet
  let x := fun t => ((q.2, q.1.1), q.1.2, q.1.2 * t)
  refine ⟨u ∘ x, g ∘ x, fun t j k => W j k (x t), ?_⟩
  intro t ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hq t ht
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈ hjet⟩

end RemovableSingularityLean.RemovalCriteria
