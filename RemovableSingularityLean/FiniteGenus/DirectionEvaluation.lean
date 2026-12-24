/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Joint evaluation of a family of direction disks

§3. Parameter differentiation in the uniform norm
commutes with evaluation. In a finite-dimensional parameter space,
continuity of this derivative can be checked in each fixed direction.
Together with the continuous spatial derivative this gives joint C¹
regularity at every interior point.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Metric Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1

/-- Evaluate either the height or the gradient of a disk at a moving
interior point. Only the spatial partial needs separate control. -/
theorem direction_evaluation {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : P → C(K, E)} {v : P → Plane → E} {a : P} {b : Plane}
    (hu : ContDiffAt ℝ 1 u a) (hb : ‖b‖ < 1)
    (he : ∀ p (y : K), v p y.val = u p y)
    (hd : ∀ᶠ q : P × Plane in 𝓝 (a, b), DifferentiableAt ℝ (v q.1) q.2 ∧
      ContinuousAt (fun z : P × Plane => fderiv ℝ (v z.1) z.2) q) :
    ContDiffAt ℝ 1 (Function.uncurry v) (a, b) := by
  classical
  let R : Plane → K := fun y =>
    if hy : y ∈ K then ⟨y, hy⟩ else ⟨b, mem_closedBall_zero_iff.mpr hb.le⟩
  have hr (y : Plane) (hy : ‖y‖ < 1) : (R y).val = y := by
    simp only [R, dite_eq_left (mem_closedBall_zero_iff.mpr hy.le)]
  have hR (y : Plane) (hy : ‖y‖ < 1) : ContinuousAt R y := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact continuousAt_id.congr ((continuousAt_id.norm.eventually (gt_mem_nhds hy)).mono
      fun z hz => (hr z hz).symm)
  let A := fun p y => (ContinuousMap.evalCLM ℝ (M := E) (R y)).comp (fderiv ℝ u p)
  let D := fun p y => fderiv ℝ (v p) y
  have hparam : ∀ᶠ q : P × Plane in 𝓝 (a, b),
      HasFDerivAt (fun p => v p q.2) (A q.1 q.2) q.1 ∧ ContinuousAt (Function.uncurry A) q := by
    filter_upwards [continuousAt_fst.eventually (hu.eventually (by decide)),
      continuousAt_snd.norm.eventually (gt_mem_nhds hb)] with q hq hy
    constructor
    · have h := (ContinuousMap.evalCLM ℝ (M := E) (R q.2)).hasFDerivAt.comp q.1
        (hq.differentiableAt one_ne_zero).hasFDerivAt
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      change v p q.2 = u p (R q.2)
      rw [← he, hr q.2 hy]
    · apply continuousAt_clm_apply.mpr
      intro w
      have hc : ContinuousAt (fun z : P × Plane => fderiv ℝ u z.1 w) q :=
        ((hq.continuousAt_fderiv one_ne_zero).comp continuousAt_fst).clm_apply continuousAt_const
      exact hc.eval ((hR q.2 hy).comp continuousAt_snd)
  obtain ⟨U, hU, ho, ha⟩ := _root_.eventually_nhds_iff.mp (hparam.and hd)
  let J := fun q : P × Plane => (A q.1 q.2).coprod (D q.1 q.2)
  refine contDiffAt_one_iff.mpr ⟨J, U, ho.mem_nhds ha, ?_, ?_⟩
  · intro q hq
    have hc := (hU q hq).1.2.prodMk (hU q hq).2.2
    let M := ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := P) (F := Plane) (G := E) ℝ
    exact (M.continuous.continuousAt.comp hc).continuousWithinAt
  · intro q hq
    have h := ho.eventually_mem hq
    exact (hasStrictFDerivAt_uncurry_coprod (f := v) (f₁ := A) (f₂ := D)
      (h.mono fun z hz => (hU z hz).1.1) (h.mono fun z hz => (hU z hz).2.1.hasFDerivAt)
      (hU q hq).1.2 (hU q hq).2.2).hasFDerivAt

end RemovableSingularityLean.FiniteGenus
