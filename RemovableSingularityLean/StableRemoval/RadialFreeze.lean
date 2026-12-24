/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCoefficient
public import RemovableSingularityLean.IntrinsicFlux.FluxLContinuous
public import RemovableSingularityLean.IntrinsicFlux.FluxBetaContinuous
import Mathlib.Tactic.Linarith

/-!
# Freezing the angular covectors uniformly

§7. The base point varies in a shrinking ball.
Continuity on the full compact frame set gives one error sequence
for both covectors and for all admissible polar frames.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "D" => fderiv ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

theorem radial_freeze {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w : E3, ⟪n,w⟫ = 0 →
      L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {R : ℕ → ℝ} (hR : Tendsto R atTop (𝓝 0)) :
    ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) ∧ ∀ᶠ i in atTop, 0 ≤ w i ∧
      ∀ p : Data, p ∈ fluxFrames → ‖p.1.1‖ ≤ R i →
        ‖(fluxLFrame F p).toContinuousLinearMap -
          (fluxLFrame F ((0,p.1.2),p.2)).toContinuousLinearMap‖ +
        ‖(fluxBetaSphere F p.1).toContinuousLinearMap -
          (fluxBetaSphere F (0,p.1.2)).toContinuousLinearMap‖ ≤ w i := by
  let L₀ := fun p : Data => (fluxLFrame F p).toContinuousLinearMap
  let B₀ := fun p : Data => (fluxBetaSphere F p.1).toContinuousLinearMap
  let Z := fun p : Data => (((0:E3),p.1.2),p.2)
  let d := fun p => ‖L₀ p - L₀ (Z p)‖ + ‖B₀ p - B₀ (Z p)‖
  let W := fun i => insert 0 (d '' {p | p ∈ fluxFrames ∧ ‖p.1.1‖ ≤ R i})
  let w := fun i => sSup (W i)
  have hc : ContinuousOn (fun p => (L₀ p,B₀ p)) fluxFrames :=
    (flux_L_continuous hL hf hell).prodMk ((flux_beta_continuous hL hf hell).comp
      continuous_fst.continuousOn (fun _ hp => hp.1.1.1))
  have hu := flux_frames_compact.uniformContinuousOn_of_continuous hc
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ t ∈ W i, t ≤ ε := by
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
    filter_upwards [hR.eventually (gt_mem_nhds hδ)] with i hi
    intro t ht
    rcases ht with h|⟨p,⟨hp,hp'⟩,rfl⟩
    · exact h.trans_le hε.le
    have hz : Z p ∈ fluxFrames := flux_frames_mem (by simp)
      (mem_sphere_zero_iff_norm.mp hp.1.1.1.2) hp.1.2 hp.2
    have hdist : dist p (Z p) < δ := by
      change dist ((p.1.1,p.1.2),p.2) (((0:E3),p.1.2),p.2) < δ
      simp only [Prod.dist_eq,dist_zero_right,dist_self,max_lt_iff]
      exact ⟨⟨hp'.trans_lt hi,hδ⟩,hδ⟩
    have h := hd p hp (Z p) hz hdist
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,max_lt_iff] at h
    unfold d
    linarith only [h.1,h.2]
  have hw : ∀ᶠ i in atTop, 0 ≤ w i ∧ ∀ t ∈ W i, t ≤ w i := by
    filter_upwards [he 1 zero_lt_one] with i hi
    have hb : BddAbove (W i) := ⟨1,hi⟩
    exact ⟨le_csSup hb (mem_insert _ _),fun _ ht => le_csSup hb ht⟩
  refine ⟨w,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he (ε/2) (half_pos hε),hw] with i hi hi'
    rw [dist_zero_right,Real.norm_of_nonneg hi'.1]
    exact (csSup_le ⟨0,mem_insert _ _⟩ hi).trans_lt (half_lt_self hε)
  filter_upwards [hw] with i hi
  exact ⟨hi.1,fun p hp hr => hi.2 (d p) (Or.inr (mem_image_of_mem d ⟨hp,hr⟩))⟩

end RemovableSingularityLean.StableRemoval
