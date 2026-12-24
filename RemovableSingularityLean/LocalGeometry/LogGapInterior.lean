/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-!
# Restricting the base chart inside both stationarity domains

Choose a Lipschitz subpatch with a prescribed interior margin. Its
image is relatively open at every point, so ambient tangential
derivatives can be read from this one parameter chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric
open scoped Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S Ω Λ U : Set Space} {p : Space} {ρ : ℝ} {u : Set Plane}
  {X Y : Plane → Space} {P : Space →L[ℝ] Plane}

/-- Restrict around the center while preserving the affine inverse. -/
theorem exists_gap_interior
    (hu : IsOpen u) (h0 : 0 ∈ u) (hx : X 0 = p) (hX : ContDiffOn ℝ 2 X u)
    (hP : ∀ x ∈ u, P (X x - p) = x) (hcov : X '' u ∈ 𝓝[S] p)
    (hY : ContinuousOn Y u) (hΩ : Ω ∈ 𝓝 p) (hΛ : Λ ∈ 𝓝 (Y 0))
    (hρ : 0 < ρ) (hd : ball p (2 * ρ) ⊆ U) :
    ∃ s : Set Plane, IsOpen s ∧ 0 ∈ s ∧ s ⊆ u ∧ (∃ K, LipschitzOnWith K X s) ∧
      (∀ x ∈ s, X '' s ∈ 𝓝[S] (X x)) ∧ (∀ x ∈ s, closedBall (X x) ρ ⊆ U) ∧
      (∀ x ∈ s, Ω ∈ 𝓝 (X x)) ∧ (∀ x ∈ s, Λ ∈ 𝓝 (Y x)) := by
  obtain ⟨V, hV, hp, hv⟩ := mem_nhdsWithin.mp hcov
  have hn := hu.mem_nhds h0
  have hc := (hX.contDiffAt hn).continuousAt
  obtain ⟨K, D, hD, hl⟩ := ((hX.contDiffAt hn).of_le (m := 1) (by decide)).exists_lipschitzOnWith
  have hb : (V ∩ ball p ρ) ∩ interior Ω ∈ 𝓝 (X 0) := by
    rw [hx]
    exact inter_mem (inter_mem (hV.mem_nhds hp) (ball_mem_nhds p hρ)) (interior_mem_nhds.mpr hΩ)
  obtain ⟨s, hs', hs, hs0⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (inter_mem hn hD) (inter_mem (hc.preimage_mem_nhds hb)
      ((hY.continuousAt hn).preimage_mem_nhds (interior_mem_nhds.mpr hΛ))))
  have hsu (x) (ha : x ∈ s) := (hs' ha).1.1
  refine ⟨s, hs, hs0, fun _ ha => hsu _ ha, ⟨K, hl.mono (fun _ ha => (hs' ha).1.2)⟩,
    ?_, ?_, fun _ ha => mem_interior_iff_mem_nhds.mp (hs' ha).2.1.2,
    fun _ ha => mem_interior_iff_mem_nhds.mp (hs' ha).2.2⟩
  · intro x ha
    have hc' : Continuous (fun z => P (z - p)) :=
      P.continuous.comp (continuous_id.sub continuous_const)
    have hmem : s ∈ 𝓝 (P (X x - p)) := by rw [hP x (hsu x ha)]; exact hs.mem_nhds ha
    have hh := inter_mem (hV.mem_nhds (hs' ha).2.1.1.1) (hc'.continuousAt.preimage_mem_nhds hmem)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hh, self_mem_nhdsWithin] with z hz hzS
    obtain ⟨y, hy, rfl⟩ := hv ⟨hz.1, hzS⟩
    refine ⟨y, ?_, rfl⟩
    have hys : P (X y - p) ∈ s := hz.2
    rwa [hP y hy] at hys
  · intro x ha
    have hxp : dist (X x) p < ρ := (hs' ha).2.1.1.2
    exact (closedBall_subset_ball' (by linarith only [hxp] : ρ + dist (X x) p < 2 * ρ)).trans hd

end RemovableSingularityLean.LocalGeometry
