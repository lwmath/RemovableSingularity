/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Localization
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Tactic.Linarith

/-!
# Gluing variations across a cutoff level

§3. Patch the field in a chart to a punctured field using the same
time interval at every starting point. Near either side of the cut the
deformed sets agree, including at the cut itself.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Set Metric Bundle
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  {X Y : (x : N) → TangentSpace I₃ x} {ε : ℝ} {Φ Ψ : ℝ → N → N} {ψ : N → ℝ}

local notation "J" => Ioo (-ε) ε

omit [IsManifold I₃ ∞ N] in
private theorem curve_replace {x : N}
    (hf : IsMIntegralCurveOn (fun t => Φ t x) X J)
    (he : ∀ t ∈ J, X (Φ t x) = Y (Φ t x)) :
    IsMIntegralCurveOn (fun t => Φ t x) Y J := by
  intro t ht
  rw [← he t ht]
  exact hf t ht

theorem white_flow_germ {x : N} (T : Set N) (hc : Continuous ψ) (hε : 0 < ε)
    (hy : ContMDiff I₃ (I₃).tangent 1 (fun z => TotalSpace.mk' E3 z (Y z)))
    (hΦ : Φ 0 = id) (hΨ : Ψ 0 = id)
    (hf : ∀ z, IsMIntegralCurveOn (fun t => Φ t z) X J)
    (hg : ∀ z, IsMIntegralCurveOn (fun t => Ψ t z) Y J)
    (hf' : ∀ t ∈ J, ∀ z, |ψ (Φ t z) - ψ z| < 1 / 8)
    (hg' : ∀ t ∈ J, ∀ z, |ψ (Ψ t z) - ψ z| < 1 / 8)
    (he : ∀ y, |ψ y - ψ x| < 3 / 8 → X y = Y y) {t : ℝ} (ht : t ∈ J) :
    Φ t '' T =ᶠ[𝓝 x] Ψ t '' T := by
  have heq (z : N) (hz : |ψ z - ψ x| < 1 / 4) : Φ t z = Ψ t z := by
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (show (0 : ℝ) ∈ J from ⟨neg_neg_of_pos hε, hε⟩) hy
      (curve_replace (hf z) ?_) (hg z) (show Φ 0 z = Ψ 0 z by rw [hΦ, hΨ]) ht
    intro s hs
    apply he
    rw [abs_lt] at hz ⊢
    obtain ⟨hl, hu⟩ := abs_lt.mp (hf' s hs z)
    constructor <;> linarith
  have hn : ∀ᶠ y in 𝓝 x, |ψ y - ψ x| < 1 / 8 := by
    have H := hc.continuousAt (x := x)
    simpa only [mem_ball, Real.dist_eq] using
      (H.eventually (ball_mem_nhds (ψ x) (by norm_num : (0 : ℝ) < 1 / 8)))
  filter_upwards [hn] with y hy'
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, hz, (heq z ?_).symm⟩
    rw [abs_lt] at hy' ⊢
    obtain ⟨hl, hu⟩ := abs_lt.mp (hf' t ht z)
    constructor <;> linarith
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, hz, heq z ?_⟩
    rw [abs_lt] at hy' ⊢
    obtain ⟨hl, hu⟩ := abs_lt.mp (hg' t ht z)
    constructor <;> linarith

omit [IsManifold I₃ ∞ N] in
theorem white_flow_patch {P : (x : N) → TangentSpace I₃ x}
    (hΦ : Φ 0 = id) (hΨ : Ψ 0 = id)
    (hf : ∀ z, IsMIntegralCurveOn (fun t => Φ t z) P J)
    (hg : ∀ z, IsMIntegralCurveOn (fun t => Ψ t z) Y J)
    (hf' : ∀ t ∈ J, ∀ z, |ψ (Φ t z) - ψ z| < 1 / 8)
    (hg' : ∀ t ∈ J, ∀ z, |ψ (Ψ t z) - ψ z| < 1 / 8)
    (hi : ∀ z, 1 / 8 ≤ ψ z → P z = X z)
    (ho : ∀ z, ψ z ≤ 7 / 8 → Y z = X z) :
    ∃ F : ℝ → N → N, F 0 = id ∧
      (∀ z, IsMIntegralCurveOn (fun t => F t z) X J) ∧
      ∀ t ∈ J, ∀ z, |ψ (F t z) - ψ z| < 1 / 8 := by
  let F : ℝ → N → N := fun t z => if 1 / 2 ≤ ψ z then Φ t z else Ψ t z
  refine ⟨F, by funext z; simp [F, hΦ, hΨ], ?_, ?_⟩
  · intro z
    by_cases hz : 1 / 2 ≤ ψ z
    · simp only [F, ite_eq_left hz]
      refine curve_replace (hf z) fun t ht => hi _ ?_
      linarith [(abs_lt.mp (hf' t ht z)).1]
    · simp only [F, ite_eq_right hz]
      refine curve_replace (hg z) fun t ht => ho _ ?_
      linarith [(abs_lt.mp (hg' t ht z)).2]
  · intro t ht z
    unfold F
    split
    · exact hf' t ht z
    · exact hg' t ht z

end RemovableSingularityLean.RemovalCriteria
