/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth phase on the affine variation of the Hessian

§5. Only the finite-dimensional expression in the
matrix entries and the angle is differentiated twice. The Hessian
of the original integrand is varied to first order.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

open Filter Topology

private theorem flux_phase_entries (P H : Mat) :
    let Q := fun u : ℝ => P + u • H
    ContDiff ℝ 2 (fun z : ℝ × ℝ => (Q z.1).det) ∧
    ContDiff ℝ 2 (fun z : ℝ × ℝ => fluxRotD (Q z.1) z.2) ∧
    ContDiff ℝ 2 (fun z : ℝ × ℝ => fluxRotB (Q z.1) z.2) := by
  intro Q
  have hq (i j) : ContDiff ℝ 2 (fun z : ℝ × ℝ => Q z.1 i j) :=
    by
      simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact contDiff_const.add (contDiff_fst.mul contDiff_const)
  have hc : ContDiff ℝ 2 (fun z : ℝ × ℝ => Real.cos z.2) := contDiff_snd.cos
  have hs : ContDiff ℝ 2 (fun z : ℝ × ℝ => Real.sin z.2) := contDiff_snd.sin
  have hdet : ContDiff ℝ 2 (fun z : ℝ × ℝ => (Q z.1).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hq 0 0).mul (hq 1 1)).sub ((hq 0 1).mul (hq 1 0))
  have hD : ContDiff ℝ 2 (fun z : ℝ × ℝ => fluxRotD (Q z.1) z.2) :=
    (((hq 0 0).mul (hs.neg.pow 2)).add ((((hq 0 1).add (hq 1 0)).mul hs.neg).mul hc)).add
      ((hq 1 1).mul (hc.pow 2))
  have hB : ContDiff ℝ 2 (fun z : ℝ × ℝ => fluxRotB (Q z.1) z.2) :=
    ((((hq 1 1).sub (hq 0 0)).mul hs).mul hc).add
      ((hq 0 1).mul ((hc.pow 2).sub (hs.pow 2)))
  exact ⟨hdet,hD,hB⟩

theorem flux_phase_path {P H : Mat} (hp : P.IsSymm) (ha : H.IsSymm)
    (hd : 0 < P.det) {t : ℝ} (ht : 0 < fluxRotD P t) :
    let Q := fun u : ℝ => P + u • H
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => fluxPhase (Q z.1) z.2) (0,t) ∧
    ∀ᶠ u in 𝓝 (0 : ℝ), deriv (fluxPhase (Q u)) t =
      Real.sqrt (Q u).det / fluxRotD (Q u) t - 1 := by
  intro Q
  have h0 : Q 0 = P := by simp [Q]
  obtain ⟨hdet,hD,hB⟩ := flux_phase_entries P H
  constructor
  · have hs : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => Real.sqrt (Q z.1).det) (0,t) :=
      hdet.contDiffAt.sqrt (by change (Q 0).det ≠ 0; rw [h0]; exact hd.ne')
    refine ((hB.contDiffAt.neg.div (hD.contDiffAt.add hs)) ?_).arctan
    change fluxRotD (Q 0) t + Real.sqrt (Q 0).det ≠ 0
    rw [h0]
    exact (add_pos ht (Real.sqrt_pos.mpr hd)).ne'
  have hu : Continuous (fun u : ℝ => (Q u).det) :=
    hdet.continuous.comp (f := fun u : ℝ => (u,t)) (continuous_id.prodMk continuous_const)
  have hv : Continuous (fun u : ℝ => fluxRotD (Q u) t) :=
    hD.continuous.comp (f := fun u : ℝ => (u,t)) (continuous_id.prodMk continuous_const)
  filter_upwards [hu.continuousAt.eventually (lt_mem_nhds (show 0 < (Q 0).det by rwa [h0])),
    hv.continuousAt.eventually (lt_mem_nhds (show 0 < fluxRotD (Q 0) t by rwa [h0]))] with u hu' hv'
  obtain ⟨hd',hb',he⟩ := flux_rotate_frame (hp.add (ha.smul u)) t
  exact (flux_phase_deriv hv' (Real.sqrt_pos.mpr hu') hd' hb'
    (he.trans (Real.sq_sqrt hu'.le).symm)).1.deriv

end RemovableSingularityLean.IntrinsicFlux
