/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Extension
public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Positivity

/-!
# Compact support of the tests in the radial flux estimate

§5. Properness gives a compact surface piece containing
the support. Each point where the test is nonzero has distance at least
the cap radius from the exterior of this piece, so a bound on the test
controls the remaining Lipschitz quotients.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric
open scoped NNReal

theorem flux_support_compact {S : Set E3} {f : E3 → ℝ} (hc : HasCompactSupport (S.domRestrict f)) :
    IsCompact (closure {x ∈ S | f x ≠ 0}) := by
  have hk := hc.isCompact.image continuous_subtype_val
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  exact fun x hx => ⟨⟨x, hx.1⟩, subset_tsupport _ hx.2, rfl⟩

private theorem flux_support_lipschitz {S K : Set E3} {d : ℝ} {f : E3 → ℝ}
    (hc : IsCompact (S ∩ K)) (hd : 0 < d) (hf : LocallyLipschitzOn S f)
    (hm : ∀ x ∈ S, f x ≠ 0 → closedBall x d ⊆ K) :
    ∃ L, LipschitzOnWith L f S := by
  obtain ⟨L, hL⟩ := (hf.mono inter_subset_left).exists_lipschitzOnWith_of_compact hc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hL.continuousOn
  let C := max L (M / d).toNNReal
  have hC : M / d ≤ (C : ℝ) :=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
  have hout (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hyK : y ∉ K) :
      dist (f x) (f y) ≤ (C : ℝ) * dist x y := by
    have hz : f y = 0 := by
      by_contra h
      exact hyK (hm y hy h (mem_closedBall_self hd.le))
    rw [hz, dist_zero_right]
    by_cases h : f x = 0
    · rw [h, norm_zero]
      exact mul_nonneg C.coe_nonneg dist_nonneg
    have hdist : d ≤ dist x y := by
      rw [dist_comm]
      exact le_of_not_ge fun hxy => hyK (hm x hx h (mem_closedBall.mpr hxy))
    exact (hM x ⟨hx, hm x hx h (mem_closedBall_self hd.le)⟩).trans
      (((div_le_iff₀ hd).mp hC).trans (mul_le_mul_of_nonneg_left hdist C.coe_nonneg))
  refine ⟨C, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  by_cases hxK : x ∈ K
  · by_cases hyK : y ∈ K
    · exact (hL.weaken (le_max_left L (M / d).toNNReal)).dist_le_mul x ⟨hx, hxK⟩ y ⟨hy, hyK⟩
    exact hout x hx y hy hyK
  rw [dist_comm, dist_comm x y]
  exact hout y hy x hx hxK

theorem flux_support {S U V K : Set E3} {d : ℝ} {f : E3 → ℝ}
    (hp : proper_in S U) (hK : IsCompact K) (hKU : K ⊆ U) (hd : 0 < d)
    (hm : ∀ x ∈ S ∩ V, closedBall x d ⊆ K) (hf : LocallyLipschitzOn S f)
    (hmargin : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    (∃ L, LipschitzOnWith L f S) ∧ HasCompactSupport (S.domRestrict f) ∧
      closure {x ∈ S | f x ≠ 0} ⊆ S ∩ V := by
  have hr : 0 < 13/4*d := by positivity
  have hc := hp.isCompact_inter hK hKU
  have hball (x) (hx : x ∈ S) (h : f x ≠ 0) : closedBall x d ⊆ K :=
    hm x ⟨hx, hmargin x hx h (mem_closedBall_self hr.le)⟩
  have hsub : {x ∈ S | f x ≠ 0} ⊆ S ∩ K :=
    fun x hx => ⟨hx.1, hball x hx.1 hx.2 (mem_closedBall_self hd.le)⟩
  refine ⟨flux_support_lipschitz hc hd hf hball, ?_, ?_⟩
  · have hk : IsCompact ((Subtype.val : S → E3) ⁻¹' K) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_val]
      exact hc
    exact HasCompactSupport.of_support_subset_isCompact hk fun x hx =>
      (hsub (show (x : E3) ∈ {y ∈ S | f y ≠ 0} from ⟨x.property, hx⟩)).2
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx _ hr
    exact ⟨(closure_minimal hsub hc.isClosed hx).1,
      hmargin y hy.1 hy.2 (mem_closedBall.mpr hxy.le)⟩

end RemovableSingularityLean.IntrinsicFlux
