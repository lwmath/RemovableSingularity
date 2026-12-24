/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Order.Zorn
import Mathlib.Order.Preorder.PairwiseChain
import Mathlib.Topology.Order.Compact

/-!
# Selection of disjoint intrinsic balls with variable radii

A maximal separated family covers the candidate points at the sum
of their two radii. The capped radius has a positive lower bound on
the compact window, so the intrinsic packing estimate gives finiteness.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature

theorem flux_select {S K A : Set E3} {d k : ℝ} (hs : embedded_surface S)
    (hK : IsCompact K) (hKS : K ⊆ S) (hA : A ⊆ K) (hd : 0 < d) (hk : 0 < k) :
    ∃ P : Set E3, P.Finite ∧ P ⊆ A ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        ENNReal.ofReal (k * cappedRadius S d p + k * cappedRadius S d q) ≤ intrinsicEDist S p q) ∧
      (∀ z ∈ A, ∃ p ∈ P, intrinsicEDist S z p <
        ENNReal.ofReal (k * cappedRadius S d z + k * cappedRadius S d p)) := by
  let r := fun x => k * cappedRadius S d x
  let F : Set (Set E3) := {P | P ⊆ A ∧
    P.Pairwise fun p q => ENNReal.ofReal (r p + r q) ≤ intrinsicEDist S p q}
  obtain ⟨P, hP, hmax⟩ := zorn_subset F (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset (fun _ h => (hc h).1), ?_⟩, fun _ h => subset_sUnion_of_mem h⟩
    exact hch.pairwise_sUnion.mpr fun _ h => (hc h).2)
  have hpos (x) (hx : x ∈ K) : 0 < r x := mul_pos hk (cappedRadius_pos hs hd (hKS hx))
  refine ⟨P, ?_, hP.1, fun _ hp _ hq => hP.2 hp hq, ?_⟩
  · have hc : ContinuousOn r K :=
      continuousOn_const.mul ((mass_radius_continuous hs d).mono hKS)
    obtain ⟨t, ht, hlow⟩ := hK.exists_forall_le' hc hpos
    have hPK := hP.1.trans hA
    refine mass_packing hs hK hKS hPK (add_pos ht ht) ?_
    intro p hp q hq hne
    exact (ENNReal.ofReal_le_ofReal (add_le_add (hlow p (hPK hp)) (hlow q (hPK hq)))).trans
      (hP.2 hp hq hne)
  intro z hz
  by_contra! hno
  have hins : insert z P ∈ F := by
    refine ⟨insert_subset hz hP.1, hP.2.insert ?_⟩
    intro p hp _
    refine ⟨hno p hp, ?_⟩
    rw [add_comm, intrinsicEDist_comm]
    exact hno p hp
  have hzp := hmax hins (subset_insert z P) (mem_insert z P)
  have h := hno z hzp
  rw [intrinsicEDist_self (hKS (hA hz))] at h
  exact (ENNReal.ofReal_pos.mpr (add_pos (hpos z (hA hz)) (hpos z (hA hz)))).not_ge h

end RemovableSingularityLean.IntrinsicFlux
