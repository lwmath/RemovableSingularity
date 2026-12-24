/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Parameter-dependent time differentiation

§2. The parameter space can be the whole unit normal
bundle. Differentiation is only in time. Keep continuity of both
functions locally so that compact sets give uniform bounds.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped ContDiff


variable {P : Type*} [TopologicalSpace P] {a b : ℝ → P → ℝ} {w : ℝ × P}

/-- Regularity needed for differentiation of a weighted measure integral. -/
@[expose] def avRegular (a : ℝ → P → ℝ) (u : ℝ × P) : Prop :=
  ContinuousAt (Function.uncurry a) u ∧
  ContinuousAt (fun v : ℝ × P => deriv (fun s => a s v.2) v.1) u ∧
  DifferentiableAt ℝ (fun s => a s u.2) u.1

theorem avRegular.congr (ha : avRegular a w)
    (he : Function.uncurry b =ᶠ[𝓝 w] Function.uncurry a) : avRegular b w := by
  have hh (u : ℝ × P) (h : Function.uncurry b =ᶠ[𝓝 u] Function.uncurry a) :
      (fun s => b s u.2) =ᶠ[𝓝 u.1] (fun s => a s u.2) :=
    h.comp_tendsto (continuousAt_id.prodMk_nhds continuousAt_const)
  exact ⟨ha.1.congr he.symm,ha.2.1.congr (he.eventuallyEq_nhds.mono fun u h => (hh u h).deriv_eq.symm),
    ha.2.2.congr_of_eventuallyEq (hh w he)⟩

theorem av_regular_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℝ} {Z V : ℝ × P → E}
    (hH : ContDiffAt ℝ 1 H (Z w))
    (hZ : ∀ᶠ u in 𝓝 w, ContinuousAt Z u ∧ ContinuousAt V u ∧
      HasDerivAt (fun t => Z (t,u.2)) (V u) u.1) :
    ∀ᶠ u in 𝓝 w, avRegular (fun t p => H (Z (t,p))) u := by
  have hd : ∀ᶠ u in 𝓝 w, ContDiffAt ℝ 1 H (Z u) ∧ ContinuousAt Z u ∧ ContinuousAt V u ∧
      HasDerivAt (fun t => Z (t,u.2)) (V u) u.1 :=
    (hZ.self_of_nhds.1.eventually (hH.eventually (by simp))).and hZ
  have hf (u : ℝ × P) (h : ContDiffAt ℝ 1 H (Z u) ∧ ContinuousAt Z u ∧
      ContinuousAt V u ∧ HasDerivAt (fun t => Z (t,u.2)) (V u) u.1) :
      HasDerivAt (fun t => H (Z (t,u.2))) (fderiv ℝ H (Z u) (V u)) u.1 :=
    (h.1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u.1 h.2.2.2
  filter_upwards [hd,hd.eventually_nhds] with u hu hn
  refine ⟨hu.1.continuousAt.comp hu.2.1,?_,(hf u hu).differentiableAt⟩
  have hc : ContinuousAt (fun v => fderiv ℝ H (Z v) (V v)) u :=
    (((hu.1.fderiv_right (m := 0) (by simp)).continuousAt.comp hu.2.1).clm_apply hu.2.2.1)
  exact hc.congr (hn.mono fun v hv => (hf v hv).deriv.symm)

end RemovableSingularityLean.LocalGeometry
