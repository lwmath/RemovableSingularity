/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniform local bounds for the bias slices

Restrict the joint function to a compact convex product. Its Lipschitz
constant controls every slice at fixed bias, including the endpoints.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric
open scoped Topology NNReal

local notation "I₀" => Icc (1/4:ℝ) (3/4)

theorem band_slice_uniform {x : E3} {f : E3 → ℝ → ℝ} {U : Set E3}
    (hu : U ∈ 𝓝 x) (ho : IsOpen U) (hc : ContDiffOn ℝ 1 f.uncurry (U ×ˢ I₀)) :
    ∃ (K : ℝ≥0) (V : Set E3), V ∈ 𝓝 x ∧ (∀ z ∈ V, ContinuousOn (f z) I₀) ∧
      (∀ z ∈ V, ∀ v ∈ I₀, ‖f z v‖ ≤ (K : ℝ)) ∧
      ∀ v ∈ I₀, LipschitzOnWith K (fun z => f z v) V := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (mem_of_mem_nhds hu))
  let V := closedBall x r
  have hk : IsCompact (V ×ˢ I₀) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hv : Convex ℝ (V ×ˢ I₀) := (convex_closedBall _ _).prod (convex_Icc _ _)
  have h := hc.mono (prod_mono_left hsub)
  obtain ⟨L, hL⟩ := h.exists_lipschitzOnWith one_ne_zero hv hk
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn h.continuousOn
  refine ⟨max L B.toNNReal, V, closedBall_mem_nhds _ hr, ?_, ?_, ?_⟩
  · intro z hz
    exact h.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hv => ⟨hz, hv⟩)
  · intro z hz v hv
    exact (hB (z, v) ⟨hz, hv⟩).trans
      ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _)))
  · intro v hv
    have H := hL.comp (LipschitzWith.prodMk_right v).lipschitzOnWith
      (s := V) (fun _ hz => ⟨hz, hv⟩)
    rw [mul_one] at H
    exact H.weaken (le_max_left _ _)

end RemovableSingularityLean.Weights
