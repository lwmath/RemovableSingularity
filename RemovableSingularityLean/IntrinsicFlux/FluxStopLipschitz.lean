/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Lipschitz bound for the stopping time

The mean value theorem gives the same bound on each side of the
center of a neighborhood. Splitting at that center avoids taking
a derivative at the exceptional point or at either endpoint.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology
open scoped Real

theorem flux_stop_lipschitz {T : ℝ → ℝ} (hc : ContinuousOn T (Icc (-π) π))
    (hb : ∀ θ ∈ Icc (-π) π, ∃ M : ℝ, 0 < M ∧ ∀ᶠ φ in 𝓝[Icc (-π) π] θ,
      φ ∈ Ioo (-π) π → φ ≠ θ → DifferentiableAt ℝ T φ ∧ ‖deriv T φ‖ ≤ M) :
    ∃ L, LipschitzOnWith L T (Icc (-π) π) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
  intro θ hθ
  obtain ⟨M, hM, hnear⟩ := hb θ hθ
  obtain ⟨a, b, hθ', h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_nhdsWithin_iff.mp hnear)
  let J := Ioo a b ∩ Icc (-π) π
  have he (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) (hne : θ ∉ Ioo x y) :
      dist (T y) (T x) ≤ M * dist y x := by
    have hu (z) (hz : z ∈ Ioo x y) : DifferentiableAt ℝ T z ∧ ‖deriv T z‖ ≤ M := by
      have hz' : z ∈ Ioo (-π) π := ⟨hx.2.1.trans_lt hz.1, hz.2.trans_le hy.2.2⟩
      exact h (show z ∈ Ioo a b from ⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩)
        (Ioo_subset_Icc_self hz') hz' (fun e => hne (e ▸ hz))
    obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_slope T hxy (hc.mono (Icc_subset_Icc hx.2.1 hy.2.2))
      (fun z hz => (hu z hz).1.differentiableWithinAt)
    have hbound := (hu z hz).2
    rw [hz', Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy.ne'))] at hbound
    simpa only [Real.dist_eq] using hbound
  have hpair (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) :
      dist (T y) (T x) ≤ M * dist y x := by
    by_cases hmid : θ ∈ Ioo x y
    · have hθJ : θ ∈ J := ⟨hθ', hθ⟩
      refine (dist_triangle _ (T θ) _).trans ((add_le_add
        (he θ y hθJ hy hmid.2 (fun h => lt_irrefl _ h.1))
        (he x θ hx hθJ hmid.1 (fun h => lt_irrefl _ h.2))).trans_eq ?_)
      rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hmid.2),
        abs_of_pos (sub_pos.mpr hmid.1), abs_of_pos (sub_pos.mpr hxy), sub_add_sub_cancel]
    exact he x y hx hy hxy hmid
  refine ⟨⟨M, hM.le⟩, J, inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hθ'))
    self_mem_nhdsWithin, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [dist_comm, dist_comm x y]
    exact hpair x y hx hy hxy
  · simp
  exact hpair y x hy hx hyx

end RemovableSingularityLean.IntrinsicFlux
