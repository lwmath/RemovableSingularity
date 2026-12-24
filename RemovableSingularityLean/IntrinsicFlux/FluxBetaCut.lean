/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.NormNum

/-!
# Smooth extension of the covector near the unit normals

Two compact neighborhoods separate the unit normals over the half
ball from the complement of the smooth domain. The cutoff equals one
on the smaller neighborhood and vanishes outside the larger one.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology
open scoped ContDiff

local notation "Cov" => E3 →L[ℝ] ℝ

theorem flux_beta_cut {g : E3 × E3 → Cov}
    (hg : ContDiffOn ℝ ∞ g ((ball (0 : E3) 1) ×ˢ ({0}ᶜ : Set E3))) :
    ∃ v : E3 × E3 → Cov, ContDiff ℝ ∞ v ∧
      ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, v =ᶠ[𝓝 p] g := by
  let U := ball (0 : E3) 1 ×ˢ ({0}ᶜ : Set E3)
  let K := closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1
  have ho : IsOpen U := isOpen_ball.prod isClosed_singleton.isOpen_compl
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hsub : K ⊆ U := by
    rintro ⟨x,n⟩ ⟨hx,hn⟩
    refine ⟨closedBall_subset_ball (by norm_num) hx, ?_⟩
    exact norm_pos_iff.mp (zero_lt_one.trans_eq (mem_sphere_zero_iff_norm.mp hn).symm)
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hk ho hsub
  obtain ⟨B,hB,hLB,hBU⟩ := exists_compact_between hL ho hLU
  obtain ⟨χ,hχ,_,hs,h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hL.isClosed hLB
  refine ⟨fun p => χ p • g p, contDiff_iff_contDiffAt.mpr fun p => ?_, fun p hp => ?_⟩
  · by_cases hp : p ∈ U
    · exact hχ.contDiffAt.smul (hg.contDiffAt (ho.mem_nhds hp))
    have hnp : p ∈ Bᶜ := fun h => hp (hBU h)
    apply (contDiffAt_const (c := (0 : Cov))).congr_of_eventuallyEq
    filter_upwards [hB.isClosed.isOpen_compl.eventually_mem hnp] with y hy
    have hz : χ y = 0 := by
      by_contra h
      exact hy (interior_subset (hs ▸ (show y ∈ Function.support χ from h)))
    exact hz ▸ zero_smul ℝ (g y)
  filter_upwards [isOpen_interior.eventually_mem (hKL hp)] with y hy
  exact (h₁ y).mp (interior_subset hy) ▸ one_smul ℝ (g y)

end RemovableSingularityLean.IntrinsicFlux
