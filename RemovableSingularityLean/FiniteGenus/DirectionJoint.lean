/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionEvaluation
public import RemovableSingularityLean.FiniteGenus.DirectionJetLimit
public import RemovableSingularityLean.RemovalCriteria.ComparisonDirichlet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint regularity of the direction disks and their spatial gradients

§3. Use the continuous representative of the
gradient on the closed disk. Only in the interior do we identify it
with the classical gradient. The uniform Hessian modulus there gives
joint continuity of its spatial derivative.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Metric InnerProductSpace RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1

variable {P : Type*} [NormedAddCommGroup P]

private theorem direction_gradient_continuous {g : P → C(K, Plane)} {w : P → Plane → Plane}
    {q : P × Plane} (hg : ContinuousAt g q.1) (hq : ‖q.2‖ < 1)
    (hw : ∀ p (y : K), w p y.val = g p y) :
    ContinuousAt (Function.uncurry w) q := by
  classical
  let R : Plane → K := fun y =>
    if hy : y ∈ K then ⟨y, hy⟩ else ⟨q.2, mem_closedBall_zero_iff.mpr hq.le⟩
  have hr (y : Plane) (hy : ‖y‖ < 1) : (R y).val = y := by
    simp only [R, dite_eq_left (mem_closedBall_zero_iff.mpr hy.le)]
  have hR : ContinuousAt R q.2 := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact continuousAt_id.congr ((continuousAt_id.norm.eventually (gt_mem_nhds hq)).mono
      fun z hz => (hr z hz).symm)
  refine ((hg.comp continuousAt_fst).eval (hR.comp continuousAt_snd)).congr ?_
  filter_upwards [continuousAt_snd.norm.eventually (gt_mem_nhds hq)] with z hz
  change g z.1 (R z.2) = w z.1 z.2
  rw [← hw, hr z.2 hz]

variable [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Parameter differentiability of the continuous first jet and the
interior Hessian modulus imply joint C¹ regularity on the half disk. -/
theorem direction_joint {a : P} {b : Plane} {u : P → C(K, ℝ)} {g : P → C(K, Plane)}
    {C : ℝ} (hC : 0 ≤ C) (hu : ContDiffAt ℝ 1 u a) (hg : ContDiffAt ℝ 1 g a)
    (hb : ‖b‖ < 1 / 2)
    (hjet : ∀ᶠ p in 𝓝 a, ∀ y : K, ‖y.val‖ < 1 →
      HasFDerivAt (diskValue (u p)) (innerSL ℝ (g p y)) y.val ∧
      ContDiffAt ℝ 2 (diskValue (u p)) y.val)
    (hm : ∀ᶠ p in 𝓝 a, ∀ x : Plane, ‖x‖ < 1 / 2 → ∀ y : Plane, dist y x < 1 / 32 →
      ‖fderiv ℝ (fderiv ℝ (diskValue (u p))) y - fderiv ℝ (fderiv ℝ (diskValue (u p))) x‖ ≤
        C * Real.sqrt (dist y x)) :
    let v := fun p => diskValue (u p)
    ContDiffAt ℝ 1 (Function.uncurry v) (a, b) ∧
    ContDiffAt ℝ 1 (Function.uncurry (fun p => gradient (v p))) (a, b) := by
  classical
  intro v
  let w := fun p (y : Plane) => if hy : y ∈ K then g p ⟨y, hy⟩ else 0
  have hw (p : P) (y : K) : w p y.val = g p y := by
    simp only [w, dite_eq_left y.property]
  have hj : ∀ᶠ p in 𝓝 a, ∀ y : Plane, ‖y‖ < 1 →
      HasGradientAt (v p) (w p y) y ∧ ContDiffAt ℝ 2 (v p) y := by
    filter_upwards [hjet] with p hp y hy
    let z : K := ⟨y, mem_closedBall_zero_iff.mpr hy.le⟩
    have he : w p y = g p z := hw p z
    rw [he]
    exact hp z hy
  let L := (toDual ℝ Plane).symm.toLinearIsometry.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := (toDual ℝ Plane).symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hder : ∀ᶠ p in 𝓝 a, ∀ y : Plane, ‖y‖ < 1 →
      HasFDerivAt (w p) (L.comp (fderiv ℝ (fderiv ℝ (v p)) y)) y := by
    filter_upwards [hj] with p hp y hy
    have hd := ((hp y hy).2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    refine (L.hasFDerivAt.comp y hd.hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hy)] with z hz
    exact (hp z hz).1.gradient.symm
  have hb' : ‖b‖ < 1 := hb.trans (by norm_num)
  have hball : ∀ᶠ q : P × Plane in 𝓝 (a, b), ‖q.2‖ < 1 :=
    continuousAt_snd.norm.eventually (gt_mem_nhds hb')
  have hfirst : ∀ᶠ q : P × Plane in 𝓝 (a, b), HasGradientAt (v q.1) (w q.1 q.2) q.2 := by
    filter_upwards [continuousAt_fst.eventually hj, hball] with q hq hy
    exact (hq q.2 hy).1
  have hsecond : ∀ᶠ q : P × Plane in 𝓝 (a, b), ContinuousAt (Function.uncurry w) q ∧
      DifferentiableAt ℝ (w q.1) q.2 := by
    filter_upwards [continuousAt_fst.eventually (hg.eventually (by decide)),
      continuousAt_fst.eventually hder, hball] with q hq hd hy
    exact ⟨direction_gradient_continuous hq.continuousAt hy hw, (hd q.2 hy).differentiableAt⟩
  constructor
  · refine direction_evaluation hu hb' ?_ ?_
    · intro p y
      simp only [v, diskValue, dite_eq_left y.property]
    filter_upwards [hfirst, hfirst.eventually_nhds, hsecond] with q hq he hc
    refine ⟨hq.differentiableAt, ((toDual ℝ Plane).continuous.continuousAt.comp hc.1).congr ?_⟩
    exact he.mono fun z hz => hz.hasFDerivAt.fderiv.symm
  · refine ContDiffAt.congr_of_eventuallyEq (direction_evaluation hg hb' hw ?_)
      (hfirst.mono fun _ h => h.gradient)
    filter_upwards [hsecond, hsecond.eventually_nhds, continuousAt_fst.eventually
      (hm.and hder).eventually_nhds, continuousAt_snd.norm.eventually (gt_mem_nhds hb)]
      with q hq hnear hmod hx
    refine ⟨hq.2, direction_jet_limit (g := w) hC hnear ?_⟩
    filter_upwards [hmod] with p hp y hy
    have hy' : ‖y‖ < 1 := by
      have h := dist_triangle y q.2 0
      rw [dist_zero_right, dist_zero_right] at h
      linarith only [hx, hy, h]
    rw [(hp.2 y hy').fderiv, (hp.2 q.2 (hx.trans (by norm_num))).fderiv,
      ← ContinuousLinearMap.comp_sub]
    exact (L.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
      (hp.1 q.2 hx y hy))

end RemovableSingularityLean.FiniteGenus
