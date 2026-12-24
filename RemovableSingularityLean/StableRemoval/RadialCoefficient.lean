/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialExpansion
public import RemovableSingularityLean.IntrinsicFlux.FluxRadialError
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The regular polar coefficient

§7. The coefficient on the frame bundle is smooth
throughout the compact set used by the last test.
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

/-- The polar coefficient before choosing a direction on a surface. -/
@[expose] noncomputable def radialFrameA (F : E3 → E3 → ℝ) (p : Data) : ℝ :=
  (fluxFrameP F p).det / fluxFrameP F p 1 1

theorem radial_coefficient_bound {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w : E3, ⟪n,w⟫ = 0 →
      L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ fluxFrames, ContDiffAt ℝ 1 (radialFrameA F) p ∧
        ‖D (radialFrameA F) p‖ ≤ M ∧ |fluxRadialError F p| ≤ M := by
  have ha (p : Data) (hp : p ∈ fluxFrames) : ContDiffAt ℝ 1 (radialFrameA F) p := by
    obtain ⟨_,he,_⟩ := flux_frame_variations hL hf hell p hp
    have hx : p.1.1 ∈ U :=
      closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hp.1.1.1.1
    have hn := mem_sphere_zero_iff_norm.mp hp.1.1.1.2
    have hg := hf _ hx _ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
    have hC : ContDiffAt ℝ 1 (fun z : Data => (joP F z.1,joH F z.1)) p :=
      (white_coefficients_smooth hg).comp p contDiffAt_fst
    have hv (i : Fin 2) : ContDiffAt ℝ 1 (fun z : Data => z.2 i) p :=
      (contDiffAt_apply ℝ (fun _ : Fin 2 => E3) i _).comp p contDiffAt_snd
    have hc (i j) : ContDiffAt ℝ 1 (fun z => fluxFrameP F z i j) p :=
      (hC.fst.clm_apply (hv i)).clm_apply (hv j)
    have hdet : ContDiffAt ℝ 1 (fun z => (fluxFrameP F z).det) p := by
      simp only [Matrix.det_fin_two]
      exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
    exact hdet.div (hc 1 1) he.ne'
  have hd : ContinuousOn (D (radialFrameA F)) fluxFrames :=
    fun p hp => ((ha p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C,hC⟩ := flux_frames_compact.exists_bound_of_continuousOn hd
  obtain ⟨K,hK,hk⟩ := flux_radial_error_bound hL hf hell
  exact ⟨max C K,hK.trans_le (le_max_right _ _),fun p hp =>
    ⟨ha p hp,(hC p hp).trans (le_max_left _ _),(hk p hp).trans (le_max_right _ _)⟩⟩

end RemovableSingularityLean.StableRemoval
