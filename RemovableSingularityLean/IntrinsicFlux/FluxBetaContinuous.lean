/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxBetaSphere
public import RemovableSingularityLean.IntrinsicFlux.FluxRadialError
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import RemovableSingularityLean.RemovalCriteria.WhiteData
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Tactic.NormNum

/-!
# Continuity of β on the normal sphere

§5. Projection from the compact space of tangent frames
onto pairs of positions and unit normals is a quotient map. The lifted
covector is continuous in operator norm, so its frame-independent value
is continuous on the base.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1

open InnerProductSpace

private theorem flux_quarter_continuous {F : E3 → E3 → ℝ} {p : Data}
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) p.1) (w : E3) :
    ContinuousAt (fun q : Data => fluxQuarterP F q.1 w) p := by
  have hc : ContDiffAt ℝ 1 (fun z => (joP F z,joH F z)) p.1 :=
    white_coefficients_smooth hg
  have hP : ContinuousAt (fun q : Data => joP F q.1) p :=
    hc.fst.continuousAt.comp (f := Prod.fst) (x := p) continuousAt_fst
  have hflip := (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ).continuous.continuousAt.comp hP
  have hw := (toDual ℝ E3).symm.continuous.continuousAt.comp
    (hflip.clm_apply (continuousAt_const (y := w)))
  have hn : ContinuousAt (fun q : Data => q.1.2) p := continuousAt_fst.snd
  exact (tubeCrossL.continuous.continuousAt.comp hn).clm_apply hw

theorem flux_beta_lift_continuous {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ContinuousOn (fun p : Data => (fluxBetaSphere F p.1).toContinuousLinearMap) fluxFrames := by
  refine continuousOn_clm_apply.mpr fun w p hp => ?_
  obtain ⟨hd,he,_,hP,hC⟩ := flux_frame_variations hl hf hell p hp
  obtain ⟨hx,hn⟩ := hp.1.1.1
  have hx' : p.1.1 ∈ U := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx
  have hn' := mem_sphere_zero_iff_norm.mp hn
  have hg := hf _ hx' _ (norm_ne_zero_iff.mp (hn'.trans_ne one_ne_zero))
  have hw := flux_quarter_continuous (p := p) hg w
  have h := flux_coeff_continuous hP (hC (continuousAt_const (y := (0 : E3))) hw) hd he
  refine ((h.1.inv₀ (Real.sqrt_pos.mpr hd).ne').mul h.2.1).continuousWithinAt.congr ?_ ?_
  · intro q hq
    exact flux_beta_sphere_eq (mem_sphere_zero_iff_norm.mp hq.1.1.1.2) hq.1.2 hq.2 w
  · exact flux_beta_sphere_eq hn' hp.1.2 hp.2 w

theorem flux_beta_continuous {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ContinuousOn (fun p => (fluxBetaSphere F p).toContinuousLinearMap)
      (K ×ˢ sphere (0 : E3) 1) := by
  let T := K ×ˢ sphere (0 : E3) 1
  let π₀ : fluxFrames → T := fun p => ⟨p.val.1,p.property.1.1.1⟩
  have hc : Continuous π₀ := continuous_subtype_val.fst.subtype_mk _
  have hs : Function.Surjective π₀ := by
    rintro ⟨⟨x,n⟩,hx,hn⟩
    have hn' := mem_sphere_zero_iff_norm.mp hn
    obtain ⟨e,he,ht⟩ := jo_patch_frame hn'
    exact ⟨⟨((x,n),e),flux_frames_mem hx hn' he ht⟩,rfl⟩
  let : CompactSpace fluxFrames := isCompact_iff_compactSpace.mp flux_frames_compact
  have hπ := Topology.IsQuotientMap.of_surjective_continuous hs hc
  rw [continuousOn_iff_continuous_domRestrict, hπ.continuous_iff]
  exact (flux_beta_lift_continuous hl hf hell).domRestrict

theorem flux_beta_radial {F : E3 → E3 → ℝ} {x n : E3} (hn : ‖n‖ = 1)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) :
    fluxBetaSphere F (x,n) n = 0 := by
  obtain ⟨e,he,ht⟩ := jo_patch_frame hn
  have hv : (joP F (x,n)).flip n = 0 := by
    ext v
    exact (joP_radial hg hh v).2
  have hz : fluxQuarterP F (x,n) n = 0 := by
    change tubeCrossL n ((toDual ℝ E3).symm ((joP F (x,n)).flip n)) = 0
    rw [hv,map_zero,map_zero]
  rw [flux_beta_sphere_eq hn he ht,hz]
  have h0 : fluxFrameChange F x n e 0 0 = 0 := (fluxVertical F (x,n) e).map_zero
  rw [h0,map_zero,mul_zero]

end RemovableSingularityLean.IntrinsicFlux
