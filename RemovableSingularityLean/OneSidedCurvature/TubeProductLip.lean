/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Positivity

/-!
# Admissibility of the product tests

§4. Work in the surface subtype. On the compact support of
the cutoff the second factor has a uniform Lipschitz constant. If
one of the points lies outside that support, the Lipschitz estimate
for the cutoff alone controls the difference.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology
open scoped NNReal ContDiff

private theorem tube_compact_mul {α : Type*} [MetricSpace α] {u v : α → ℝ} {K : ℝ≥0}
    (hk : HasCompactSupport u) (hu : LipschitzWith K u) (hv : LocallyLipschitz v) :
    ∃ C, LipschitzWith C (u * v) := by
  let s := tsupport u
  have hs : IsCompact s := hk.isCompact
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    hv.locallyLipschitzOn
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hL.continuousOn
  let G := fun x => (u x,v x)
  have hG : LipschitzOnWith (max K L) G s := hu.lipschitzOnWith.prodMk hL
  have hm : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  obtain ⟨A,hA⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hs.image_of_continuousOn hG.continuousOn) hm.locallyLipschitz.locallyLipschitzOn
  let C := max (A * max K L) (B.toNNReal * K)
  have hin : LipschitzOnWith C (u * v) s :=
    (hA.comp hG (mapsTo_image G s)).weaken (le_max_left _ _)
  have hout (x y) (hy : u y = 0) :
      dist ((u * v) x) ((u * v) y) ≤ (C : ℝ) * dist x y := by
    by_cases hx : u x = 0
    · simp only [Pi.mul_apply, hx, hy, zero_mul, dist_self]
      exact mul_nonneg (by positivity) dist_nonneg
    have hb : ‖v x‖ ≤ (B.toNNReal : ℝ) :=
      (hB x (subset_tsupport u hx)).trans (Real.le_coe_toNNReal B)
    have hd := hu.dist_le_mul x y
    rw [hy, dist_zero_right] at hd
    rw [Pi.mul_apply, Pi.mul_apply, hy, zero_mul, dist_zero_right, norm_mul, mul_comm ‖u x‖]
    calc
      _ ≤ (B.toNNReal : ℝ) * (K * dist x y) :=
        mul_le_mul hb hd (norm_nonneg _) (by positivity)
      _ = ((B.toNNReal * K : ℝ≥0) : ℝ) * dist x y := by rw [NNReal.coe_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg
  refine ⟨C,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hy : u y = 0
  · exact hout x y hy
  by_cases hx : u x = 0
  · rw [dist_comm, dist_comm x y]
    exact hout y x hx
  exact hin.dist_le_mul x (subset_tsupport u hx) y (subset_tsupport u hy)

/-- Both products are compactly supported relative to the surface
and Lipschitz there. Their Lipschitz constants may depend on the cutoff. -/
theorem tube_product_lip {M : Set E3} {u v : E3 → ℝ}
    (hk : HasCompactSupport (M.domRestrict u))
    (hu : ∃ K, LipschitzOnWith K u M)
    (hv : ∀ y ∈ M, ∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K v (M ∩ V)) :
    (HasCompactSupport (M.domRestrict (u * v)) ∧ ∃ K, LipschitzOnWith K (u * v) M) ∧
    (HasCompactSupport (M.domRestrict (u ^ 2 * v)) ∧ ∃ K, LipschitzOnWith K (u ^ 2 * v) M) := by
  obtain ⟨K,hK⟩ := hu
  have hloc : LocallyLipschitzOn M v := by
    intro y hy
    obtain ⟨V,hV,L,hL⟩ := hv y hy
    exact ⟨L,M ∩ V,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hV),hL⟩
  obtain ⟨L,hL⟩ := tube_compact_mul hk hK.to_restrict hloc.restrict
  obtain ⟨C,hC⟩ := tube_compact_mul hk hK.to_restrict hL.locallyLipschitz
  rw [sq, mul_assoc]
  exact ⟨⟨hk.mul_right (f' := M.domRestrict v),L,lipschitzOnWith_iff_restrict.mpr hL⟩,
    hk.mul_right (f' := M.domRestrict (u * v)),C,lipschitzOnWith_iff_restrict.mpr hC⟩

end RemovableSingularityLean.OneSidedCurvature
