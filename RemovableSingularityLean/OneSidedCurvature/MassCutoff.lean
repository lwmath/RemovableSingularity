/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A fixed ambient cutoff for the unweighted estimate

§4. Choose the cutoff and its derivative bound from the two
ambient regions before restricting the test to a surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

theorem mass_cutoff {K U : Set E3} (hk : IsCompact K) (ho : IsOpen U) (hu : K ⊆ U) :
    ∃ (w : E3 → ℝ) (L : ℝ), ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ tsupport w ⊆ U ∧
      (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ K, w x = 1) ∧
      0 ≤ L ∧ ∀ x, ‖fderiv ℝ w x‖ ≤ L := by
  obtain ⟨V, hV, hKV, hVU⟩ := exists_compact_between hk ho hu
  obtain ⟨w, hw, hr, hs, h₁⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_interior hk.isClosed hKV
  have ht : tsupport w ⊆ V := by
    rw [tsupport, hs]
    exact closure_minimal interior_subset hV.isClosed
  have hc : HasCompactSupport w := hV.of_isClosed_subset (isClosed_tsupport w) ht
  obtain ⟨L, hL⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hw.continuous_fderiv one_ne_zero)
  exact ⟨w, L, hw, hc, ht.trans hVU, fun x => hr ⟨x, rfl⟩, fun x hx => (h₁ x).mp hx,
    (norm_nonneg _).trans (hL 0), hL⟩

end RemovableSingularityLean.OneSidedCurvature
