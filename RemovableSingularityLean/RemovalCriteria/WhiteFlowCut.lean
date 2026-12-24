/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Flow
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum

/-!
# Uniform control of a cutoff along a variation

Apply the mean value theorem to the scalar cutoff along every trajectory.
The derivative along the vector field is continuous and vanishes off the
compact support, so one time interval works for every initial point.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Bundle Set Filter
open scoped Bundle ContDiff Manifold Topology

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  {X : (x : N) → TangentSpace I₃ x} {ε : ℝ} {Φ : ℝ → N → N}

/-- The variation changes the cutoff by less than one eighth, uniformly in the initial point. -/
theorem white_flow_cut {ψ : N → ℝ} (hψ : ContMDiff I₃ I₁ 1 ψ)
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hk : IsCompact (closure {x | X x ≠ 0})) (hε : 0 < ε) (hφ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ t ∈ Ioo (-δ) δ, ∀ x, |ψ (Φ t x) - ψ x| < 1 / 8 := by
  let D : N → ℝ := fun x => mfderiv I₃ I₁ ψ x (X x)
  have hc : Continuous D :=
    (contMDiff_snd_tangentBundle_modelSpace (n := 1) ℝ I₁).continuous.comp
      ((hψ.continuous_tangentMap le_rfl).comp hx.continuous)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  let M := max C 1
  have hM : 0 < M := one_pos.trans_le (le_max_right _ _)
  have hb (x : N) : ‖D x‖ ≤ M := by
    by_cases hz : X x = 0
    · have h0 : D x = 0 := by unfold D; rw [hz, map_zero]; rfl
      rw [h0, norm_zero]
      exact hM.le
    · exact (hC x (subset_closure hz)).trans (le_max_left _ _)
  let δ := min ε (1 / 8 / M)
  have hδ : 0 < δ := lt_min hε (div_pos (by norm_num) hM)
  have hδε : δ ≤ ε := min_le_left _ _
  refine ⟨δ, hδ, hδε, ?_⟩
  intro t ht x
  have hd (s : ℝ) (hs : s ∈ Ioo (-ε) ε) :
      HasDerivWithinAt (fun r => ψ (Φ r x)) (D (Φ s x)) (Ioo (-ε) ε) s := by
    have hp := (hψ (Φ s x)).mdifferentiableAt one_ne_zero
    have hc' := hp.hasMFDerivAt.comp_hasMFDerivWithinAt s (hf x s hs)
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    refine (hasMFDerivWithinAt_iff_hasFDerivWithinAt (𝕜 := ℝ)
      (f := fun r : ℝ => ψ (Φ r x)) (x := s)
      (f' := ContinuousLinearMap.toSpanSingleton ℝ (D (Φ s x)))).mp ?_
    apply hc'.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    change ℝ at a
    change mfderiv I₃ I₁ ψ (Φ s x) (a • X (Φ s x)) = a • mfderiv I₃ I₁ ψ (Φ s x) (X (Φ s x))
    rw [map_smul]
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have ht' := Ioo_subset_Ioo (neg_le_neg hδε) hδε ht
  have h := (convex_Ioo (-ε) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun s => D (Φ s x)) hd (fun s _ => hb (Φ s x)) h0 ht'
  rw [hφ, id_eq, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm] at h
  exact h.trans_lt ((lt_div_iff₀ hM).mp ((abs_lt.mpr ht).trans_le (min_le_right _ _)))

end RemovableSingularityLean.RemovalCriteria
