/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLRotate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Zero mean in the rotating frame

§5. The mean is taken in the space of ambient
covectors. Evaluation on a fixed ambient vector reduces the
integral to the fixed-basis primitive.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1

/-- Rotate only the ordered frame, holding position and unit normal fixed. -/
@[expose] noncomputable def fluxOrbit (p : Data) (t : ℝ) : Data := (p.1,fluxRotate p.2 t)

theorem flux_orbit_smooth : ContDiff ℝ ∞ (Function.uncurry fluxOrbit) := by
  refine contDiff_fst.fst.prodMk (contDiff_pi.mpr fun i => ?_)
  have hv (j : Fin 2) : ContDiff ℝ ∞ (fun q : Data × ℝ => q.1.2 j) :=
    (contDiff_apply ℝ (fun _ : Fin 2 => E3) j).comp contDiff_fst.snd
  fin_cases i
  · exact (contDiff_snd.cos.smul (hv 0)).add (contDiff_snd.sin.smul (hv 1))
  · exact (contDiff_snd.sin.neg.smul (hv 0)).add (contDiff_snd.cos.smul (hv 1))

theorem flux_orbit_mem {p : Data} (hp : p ∈ fluxFrames) (t : ℝ) :
    fluxOrbit p t ∈ fluxFrames := by
  obtain ⟨hu,hv⟩ := flux_rotate_ortho hp.1.2 hp.2 t
  exact flux_frames_mem hp.1.1.1.1 (mem_sphere_zero_iff_norm.mp hp.1.1.1.2) hu hv

theorem flux_L_frame_mean {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∀ {x n b : E3}, x ∈ K → ‖n‖ = 1 → ‖b‖ = 1 → ⟪n,b⟫ = 0 →
    let p : Data := ((x,n),fluxOrientedFrame n b)
    (∫ t in (0 : ℝ)..2*π, (fluxLFrame F (fluxOrbit p t)).toContinuousLinearMap) = 0 := by
  intro x n b hx hn hb ho p
  let e := fluxOrientedFrame n b
  let P := frameHessian (F x) n e
  let H := fluxNormalChange F x n e
  have hx' : x ∈ U := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx
  have hg := hf x hx' n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  obtain ⟨he,ht⟩ := flux_oriented_frame hn hb ho
  obtain ⟨hp,hq⟩ := higher_frame_elliptic hg (hell x hx' n hn) le_rfl he ht
  have hd := (sq_pos_of_pos hl).trans_le (higher_det_bounds hl hp hq).1
  have hmem : p ∈ fluxFrames := flux_frames_mem hx hn he ht
  have hrot : Continuous (fluxOrbit p) :=
    flux_orbit_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun t => (fluxLFrame F (fluxOrbit p t)).toContinuousLinearMap) :=
    (flux_L_continuous hl hf hell).comp_continuous hrot (flux_orbit_mem hmem)
  ext w
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  let v := fun i => ⟪e i,w⟫
  have h (t) : (fluxLFrame F (fluxOrbit p t)).toContinuousLinearMap w = fluxL P H t v :=
    flux_L_rotate hn hb ho hp hd t w
  simp_rw [h]
  exact (flux_L_primitive hl hp hq (H := H) (fun u =>
    flux_frame_change_symm hg e 0 (u 0 • e 0 + u 1 • e 1)) v).2.2

end RemovableSingularityLean.IntrinsicFlux
