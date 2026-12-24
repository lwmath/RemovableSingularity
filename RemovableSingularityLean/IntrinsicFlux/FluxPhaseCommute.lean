/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Mixed derivatives of the phase

§5. The two variables are the affine variation of the
matrix entries and the rotation angle. Only the resulting scalar
phase needs two derivatives here.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Filter Topology

private theorem flux_phase_line {g : ℝ × ℝ → ℝ} {r : ℝ → ℝ → ℝ × ℝ} {a b : ℝ}
    {v w : ℝ × ℝ} (hg : ContDiffAt ℝ 2 g (r a b))
    (hr : HasDerivAt (fun x => r x b) v a) (hu : ∀ x, HasDerivAt (r x) w b) :
    HasDerivAt (fun x => deriv (fun y => g (r x y)) b)
      (fderiv ℝ (fderiv ℝ g) (r a b) v w) a := by
  have hd := (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have h : HasDerivAt (fun x => fderiv ℝ g (r x b) w) (fderiv ℝ (fderiv ℝ g) (r a b) v w) a := by
    simpa only [Function.comp_apply,map_zero,add_zero] using
      (hd.hasFDerivAt.comp_hasDerivAt a (f := fun x => r x b) hr).clm_apply (hasDerivAt_const _ w)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hr.continuousAt.tendsto.eventually (hg.eventually (by simp))] with x hx
  exact ((hx.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt b (f := r x) (hu x)).deriv

theorem flux_phase_commute {g : ℝ × ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g (0,t)) :
    HasDerivAt (fun v => deriv (fun u => g (u,v)) 0)
      (deriv (fun u => deriv (fun v => g (u,v)) t) 0) t := by
  have hu (v : ℝ) : HasDerivAt (fun u : ℝ => (u,v)) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hv (u : ℝ) : HasDerivAt (fun v : ℝ => (u,v)) (0,1) t :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have h₁ := flux_phase_line (r := fun x y => (x,y)) (a := 0) (b := t) hg (hu t) hv
  have h₂ := flux_phase_line (r := fun x y => (y,x)) (a := t) (b := 0) hg (hv 0) hu
  rw [h₁.deriv,hg.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) (1,0) (0,1)]
  exact h₂

end RemovableSingularityLean.IntrinsicFlux
