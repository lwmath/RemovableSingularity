/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.LevelLeaves
import Mathlib.Tactic.NormNum

/-!
# Small variations of the flat family of comparison graphs

At zero scale the height is the last coordinate. Its spatial differential
therefore vanishes on an entire neighborhood in that slice. Continuity of
the two partial derivatives gives estimates for all nearby slices, which
pass to any family locally equal to such a slice.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology

local notation "P" => (E3 × E3) × ℝ
local notation "π₂" => ContinuousLinearMap.snd ℝ (E3 × E3) ℝ

private theorem direction_slice_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : P} {f : ℝ × P → E} (hf : ContDiffAt ℝ 1 f (0, q))
    {L : P →L[ℝ] E} (h₀ : fderiv ℝ (fun p => f (0, p)) q = L) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z : ℝ × P in 𝓝 (0, q), ‖fderiv ℝ (fun p => f (z.1, p)) z.2 - L‖ < r := by
  have hc : ContDiffAt ℝ 1
      (Function.uncurry (fun z : ℝ × P => fun p => f (z.1, p))) ((0, q), q) :=
    hf.comp (f := fun a : (ℝ × P) × P => (a.1.1, a.2)) ((0, q), q)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd := (hc.fderiv contDiffAt_snd (m := 0) (by norm_num)).continuousAt
  have h : ContinuousAt (fun z : ℝ × P => ‖fderiv ℝ (fun p => f (z.1, p)) z.2 - L‖) (0, q) :=
    (hd.sub continuousAt_const).norm
  exact h.eventually (gt_mem_nhds (by dsimp only; rw [h₀, sub_self, norm_zero]; exact hr))

private theorem direction_spatial_congr {q : P} {U V : P → ℝ} (he : V =ᶠ[𝓝 q] U) :
    diskSpatial V =ᶠ[𝓝 q] diskSpatial U := by
  filter_upwards [he.eventuallyEq_nhds] with p hp
  have hi : ContinuousAt (fun y : E3 => ((y, p.1.2), p.2)) p.1.1 :=
    (continuousAt_id.prodMk_nhds continuousAt_const).prodMk_nhds continuousAt_const
  exact (hp.comp_tendsto hi).fderiv_eq

/-- Uniform local bounds on the heights and spatial derivatives of the slices. -/
theorem direction_small {q : P} {f : ℝ × P → ℝ}
    (hf : ContDiffAt ℝ 1 f (0, q))
    (hg : ContDiffAt ℝ 1 (fun z : ℝ × P => diskSpatial (fun p => f (z.1, p)) z.2) (0, q))
    (hz : ∀ᶠ p in 𝓝 q, f (0, p) = p.2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : ℝ × P in 𝓝 (0, q), ∀ V : P → ℝ, V =ᶠ[𝓝 z.2] (fun p => f (z.1, p)) →
      ContDiffAt ℝ 1 V z.2 ∧ ‖fderiv ℝ V z.2 - π₂‖ < 1 / 16 ∧ |V z.2 - z.2.2| < 1 / 8 ∧
      ContDiffAt ℝ 1 (diskSpatial V) z.2 ∧ ‖diskSpatial V z.2‖ < ε ∧
      ‖fderiv ℝ (diskSpatial V) z.2‖ < ε / 2 := by
  let g := fun z : ℝ × P => diskSpatial (fun p => f (z.1, p)) z.2
  change ContDiffAt ℝ 1 g (0, q) at hg
  have h₀ : (fun p => f (0, p)) =ᶠ[𝓝 q] (π₂) := hz
  have h₀d : fderiv ℝ (fun p => f (0, p)) q = π₂ :=
    h₀.fderiv_eq.trans (π₂).hasFDerivAt.fderiv
  have hg₀ : (fun p => g (0, p)) =ᶠ[𝓝 q] (fun _ => 0) := by
    refine (direction_spatial_congr h₀).trans (Eventually.of_forall fun p => ?_)
    change fderiv ℝ (fun _ : E3 => p.2) p.1.1 = 0
    exact (hasFDerivAt_const _ _).fderiv
  have hg₀d : fderiv ℝ (fun p => g (0, p)) q = 0 :=
    hg₀.fderiv_eq.trans (hasFDerivAt_const _ _).fderiv
  have hval : ∀ᶠ z : ℝ × P in 𝓝 (0, q), |f z - z.2.2| < 1 / 8 := by
    have hh : ContinuousAt (fun z : ℝ × P => |f z - z.2.2|) (0, q) :=
      (hf.continuousAt.sub continuousAt_snd.snd).abs
    exact hh.eventually (gt_mem_nhds (by dsimp only; rw [hz.self_of_nhds]; norm_num))
  have hgsmall : ∀ᶠ z in 𝓝 ((0 : ℝ), q), ‖g z‖ < ε :=
    hg.continuousAt.norm.eventually (gt_mem_nhds (by
      change ‖g (0, q)‖ < ε
      rw [show g (0, q) = 0 from hg₀.eq_of_nhds, norm_zero]
      exact he))
  filter_upwards [hf.eventually (by simp), hg.eventually (by simp), hval, hgsmall,
    direction_slice_small hf h₀d (by norm_num : (0 : ℝ) < 1 / 16),
    direction_slice_small hg hg₀d (half_pos he)] with z hf' hg' hval' hgsmall' hd hgD V hV
  rw [sub_zero] at hgD
  have hs : diskSpatial V =ᶠ[𝓝 z.2] (fun p => g (z.1, p)) := direction_spatial_congr hV
  have hi : ContDiffAt ℝ 1 (fun p : P => (z.1, p)) z.2 := contDiffAt_const.prodMk contDiffAt_id
  refine ⟨(hf'.comp z.2 (f := fun p => (z.1, p)) hi).congr_of_eventuallyEq hV, ?_, ?_,
    (hg'.comp z.2 (f := fun p => (z.1, p)) hi).congr_of_eventuallyEq hs, ?_, ?_⟩
  · rw [hV.fderiv_eq]
    exact hd
  · rw [hV.eq_of_nhds]
    exact hval'
  · rw [hs.eq_of_nhds]
    exact hgsmall'
  · rw [hs.fderiv_eq]
    exact hgD

end RemovableSingularityLean.FiniteGenus
