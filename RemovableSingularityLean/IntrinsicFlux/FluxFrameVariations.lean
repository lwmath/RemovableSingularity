/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFrames
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Tactic.NormNum

/-!
# First variations on tangent frames

§5. The entries of the vertical Hessian and their
variations along continuous ambient directions are continuous.
The variation uses only the first derivative of the Hessian.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "U" => ball (0 : E3) 1

/-- Vertical Hessian in the moving two-frame. -/
@[expose] noncomputable def fluxFrameP (F : E3 → E3 → ℝ) (p : Data) : Mat :=
  frameHessian (F p.1.1) p.1.2 p.2

theorem flux_frame_variations {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∀ p ∈ fluxFrames,
      let P := fluxFrameP F
      0 < (P p).det ∧ 0 < P p 1 1 ∧
      ContinuousAt (fun q : Data => joH F q.1) p ∧
      (∀ i j, ContinuousAt (fun q => P q i j) p) ∧
      ∀ {u w : Data → E3}, ContinuousAt u p → ContinuousAt w p → ∀ i j,
        ContinuousAt (fun q => fluxFrameChange F q.1.1 q.1.2 q.2 (u q) (w q) i j) p := by
  rintro ⟨⟨x,n⟩,e⟩ ⟨⟨⟨⟨hx,hn⟩,_⟩,he⟩,ht⟩ P
  let p : Data := ((x,n),e)
  have hx' : x ∈ U := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx
  have hn' := mem_sphere_zero_iff_norm.mp hn
  have hg := hf x hx' n (norm_ne_zero_iff.mp (hn'.trans_ne one_ne_zero))
  obtain ⟨hs,hsize⟩ := higher_frame_elliptic hg (hell x hx' n hn') le_rfl he ht
  have hd : l ≤ P p 1 1 := by simpa [frameQuadratic] using! (hsize 0 1).1
  have hc : ContDiffAt ℝ 1 (fun z => (joP F z,joH F z)) (x,n) :=
    white_coefficients_smooth hg
  have hv (i : Fin 2) : ContinuousAt (fun q : Data => q.2 i) p :=
    ((continuous_apply i).comp continuous_snd).continuousAt
  have hP : ContinuousAt (fun q : Data => joP F q.1) p :=
    hc.fst.continuousAt.comp (f := Prod.fst) (x := p) continuousAt_fst
  refine ⟨(sq_pos_of_pos hl).trans_le (higher_det_bounds hl hs hsize).1,hl.trans_le hd,
    hc.snd.continuousAt.comp (f := Prod.fst) (x := p) continuousAt_fst,
    fun i j => (hP.clm_apply (hv i)).clm_apply (hv j),?_⟩
  intro u w hu hw i j
  have hD : ContinuousAt (fun q : Data => fderiv ℝ (joP F) q.1) p :=
    (hc.fst.continuousAt_fderiv one_ne_zero).comp (f := Prod.fst) (x := p)
      continuousAt_fst
  exact ((hD.clm_apply (hu.prodMk hw)).clm_apply (hv i)).clm_apply (hv j)

end RemovableSingularityLean.IntrinsicFlux
