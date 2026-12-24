/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Support
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Finite localization of a Lipschitz surface test

§2. Construct an ambient smooth partition on
the compact relative support. The test only needs to be Lipschitz on
the surface, which need not be compact or closed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set
open scoped NNReal Manifold ContDiff

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S k : Set Space} {ψ : Space → ℝ} {K : ℝ≥0}

private theorem lipschitzOnWith_gap_partition_mul {ρ : Space → ℝ}
    (hk : IsCompact k) (hks : k ⊆ S) (hsupp : ∀ x ∈ S, ψ x ≠ 0 → x ∈ k)
    (hψ : LipschitzOnWith K ψ S) (hρ : ContDiff ℝ 1 ρ) (hb : ∀ x, ‖ρ x‖ ≤ 1) :
    ∃ L, LipschitzOnWith L (fun x => ρ x * ψ x) S := by
  let G := fun x => (x, ψ x)
  have hg : LipschitzOnWith (max 1 K) G S := LipschitzWith.id.lipschitzOnWith.prodMk hψ
  have hc : IsCompact (G '' k) := hk.image_of_continuousOn (hg.mono hks).continuousOn
  have hm : ContDiff ℝ 1 (fun p : Space × ℝ => ρ p.1 * p.2) :=
    (hρ.comp contDiff_fst).mul contDiff_snd
  obtain ⟨B, hB⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hm.locallyLipschitz.locallyLipschitzOn
  let L := max K (B * max 1 K)
  have hin : LipschitzOnWith L (fun x => ρ x * ψ x) k :=
    (hB.comp (hg.mono hks) (mapsTo_image G k)).weaken (le_max_right _ _)
  have hout (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hz : ψ y = 0) :
      dist (ρ x * ψ x) (ρ y * ψ y) ≤ (L : ℝ) * dist x y := by
    have h := (hψ.weaken (show K ≤ L from le_max_left _ _)).dist_le_mul x hx y hy
    rw [hz, dist_zero_right] at h
    rw [hz, mul_zero, dist_zero_right, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb x)).trans h
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  by_cases hy' : ψ y = 0
  · exact hout x hx y hy hy'
  by_cases hx' : ψ x = 0
  · rw [dist_comm, dist_comm x y]
    exact hout y hy x hx hx'
  exact hin.dist_le_mul x (hsupp x hx hx') y (hsupp y hy hy')

/-- A Lipschitz test with compact relative support is a finite sum of
Lipschitz tests supported compactly inside individual cover members. -/
theorem exists_gap_surface_partition {ι : Type*} {O : ι → Set Space}
    (ho : ∀ j, IsOpen (O j)) (hcover : S ⊆ ⋃ j, O j)
    (hψ : LipschitzOnWith K ψ S) (hc : HasCompactSupport (S.domRestrict ψ)) :
    ∃ (u : Finset ι) (η : u → Space → ℝ), (∀ y ∈ S, ∑ j, η j y = ψ y) ∧
      ∀ j : u, (∃ L, LipschitzOnWith L (η j) S) ∧
        ∃ k : Set Space, IsCompact k ∧ k ⊆ S ∩ O j.val ∧ ∀ y ∈ S, η j y ≠ 0 → y ∈ k := by
  classical
  let k := Subtype.val '' tsupport (S.domRestrict ψ)
  have hk : IsCompact k := hc.isCompact.image continuous_subtype_val
  have hks : k ⊆ S := fun _ ⟨x, _, he⟩ => he ▸ x.property
  have hsupp (y) (hy : y ∈ S) (hne : ψ y ≠ 0) : y ∈ k :=
    ⟨⟨y, hy⟩, subset_tsupport _ (show (⟨y, hy⟩ : S) ∈ Function.support (S.domRestrict ψ)
      from hne), rfl⟩
  obtain ⟨u, hu⟩ := hk.elim_finite_subcover O ho (hks.trans hcover)
  have hku : k ⊆ ⋃ j : u, O j.val := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp (hu hx)
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hjx⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Space)
    hk.isClosed (fun j : u => O j.val) (fun j => ho j.val) hku
  refine ⟨u, fun j y => ρ j y * ψ y, ?_, ?_⟩
  · intro y hy
    rw [← Finset.sum_mul]
    by_cases hz : ψ y = 0
    · rw [hz, mul_zero]
    · rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one (hsupp y hy hz), one_mul]
  · intro j
    refine ⟨lipschitzOnWith_gap_partition_mul hk hks hsupp hψ
      ((contMDiff_iff_contDiff.mp (ρ j).contMDiff).of_le (by simp)) ?_,
      k ∩ tsupport (ρ j), hk.inter_right (isClosed_tsupport _),
      inter_subset_inter hks (hρ j), ?_⟩
    · intro y
      rw [Real.norm_of_nonneg (ρ.nonneg j y)]
      exact ρ.le_one j y
    · intro y hy hne
      exact ⟨hsupp y hy (right_ne_zero_of_mul hne),
        subset_tsupport _ (left_ne_zero_of_mul hne)⟩

end RemovableSingularityLean.LocalGeometry
