/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform second differences of the averaging kernels

At scales above the distance between two points, cancellation in the
center costs the square of the ratio of distance to scale.
-/

public section

namespace RemovableSingularityLean.LocalGeometry.GraphBound

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {ν K : ℝ} {a : Fin 3 → ℝ}

private theorem diff_two {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {U : Set V} {L : ℝ} (hc : ContDiff ℝ ∞ f)
    (hu : Convex ℝ U) (hb : ∀ x ∈ U, ‖D (D f) x‖ ≤ L)
    {x h : V} (hx : x ∈ U) (hp : x + h ∈ U) (hm : x - h ∈ U) :
    |f (x + h) + f (x - h) - 2 * f x| ≤ L * ‖h‖ ^ 2 := by
  let V' := {y | y ∈ U ∧ y - h ∈ U}
  have hV : Convex ℝ V' := by
    simpa only [V', sub_eq_add_neg, Set.preimage, Set.inter_def, Set.mem_ofPred_eq] using hu.inter (hu.translate_preimage_left (-h))
  have hd := hc.differentiable (by simp)
  have he := (hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hdiff (y : V) : HasFDerivAt (fun z => f z - f (z - h))
      (D f y - D f (y - h)) y := by
    simpa [Pi.sub_def, Function.comp_def] using (hd y).hasFDerivAt.sub ((hd (y - h)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const h))
  have hbound (y) (hy : y ∈ V') :
      ‖D (fun z => f z - f (z - h)) y‖ ≤ L * ‖h‖ := by
    rw [(hdiff y).fderiv]
    simpa using hu.norm_image_sub_le_of_norm_fderiv_le (fun z _ => he z) hb hy.2 hy.1
  have H := hV.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hdiff z).differentiableAt) hbound (show x ∈ V' from ⟨hx,hm⟩)
    (show x + h ∈ V' from ⟨hp, by simpa⟩)
  rw [show f (x + h) + f (x - h) - 2 * f x = f (x + h) - f x - (f x - f (x - h)) by ring]
  simpa [Real.norm_eq_abs, sq, mul_assoc] using H

theorem smooth_kernel_bounds {k : (Fin 3 → ℝ) → E → ℝ} (K : ℝ)
    (hk : ContDiff ℝ ∞ (Function.uncurry k)) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : Fin 3 → ℝ, ‖a‖ ≤ K →
      ∀ z : E, ‖z‖ ≤ 2 →
        |k a z| ≤ B ∧
        (∀ b, ‖b‖ ≤ K → |k a z - k b z| ≤ B * ‖a - b‖) ∧
        (∀ h : E, ‖h‖ ≤ 1 → |k a (z + h) + k a (z - h) - 2 * k a z| ≤ B * ‖h‖ ^ 2) := by
  let U := (closedBall (0 : Fin 3 → ℝ) K) ×ˢ (closedBall (0 : E) 3)
  have hu : IsCompact U := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hv : Convex ℝ U := (convex_closedBall _ _).prod (convex_closedBall _ _)
  obtain ⟨B,hB⟩ := hu.exists_bound_of_continuousOn hk.continuous.continuousOn
  obtain ⟨C,hC⟩ := hu.exists_bound_of_continuousOn
    (hk.continuous_fderiv (by simp)).continuousOn
  obtain ⟨L,hL⟩ := hu.exists_bound_of_continuousOn
    ((hk.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).continuousOn
  let M := max 1 (max B (max C L))
  have h1 : 0 < M := lt_of_lt_of_le one_pos (le_max_left ..)
  have hm : B ≤ M ∧ C ≤ M ∧ L ≤ M := by unfold M; simp
  refine ⟨M,h1,?_⟩
  intro a ha z hz
  have mem : (a,z) ∈ U := ⟨mem_closedBall_zero_iff.mpr ha,mem_closedBall_zero_iff.mpr
    (hz.trans (by norm_num))⟩
  refine ⟨(Real.norm_eq_abs _ ▸ hB _ mem).trans hm.1, ?_, ?_⟩
  · intro b hb
    have H := hv.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hk.differentiable (by simp) y)
      (fun y hy => (hC y hy).trans hm.2.1)
      (show (b,z) ∈ U from ⟨mem_closedBall_zero_iff.mpr hb,mem.2⟩) mem
    simpa [Function.uncurry, Prod.norm_def, Real.norm_eq_abs] using H
  · intro h hh
    have hp : (a,z) + (0,h) ∈ U := by
      exact ⟨by simpa using mem.1,mem_closedBall_zero_iff.mpr
        ((norm_add_le z h).trans (by linarith))⟩
    have hn : (a,z) - (0,h) ∈ U := by
      exact ⟨by simpa using mem.1,mem_closedBall_zero_iff.mpr
        ((norm_sub_le z h).trans (by linarith))⟩
    have H := diff_two hk hv (fun y hy => (hL y hy).trans hm.2.2) mem hp hn
    simpa [Function.uncurry, Prod.norm_def] using H

theorem kernel_mass_lower (hν : 0 < ν) (K : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ a : Fin 3 → ℝ, ‖a‖ ≤ K →
      (∀ z, ν * ‖z‖ ^ 2 ≤ quad a z) → b ≤ ∫ z, kernel ν a z := by
  let U := closedBall (0 : Fin 3 → ℝ) K ∩ {a | ∀ z, ν * ‖z‖ ^ 2 ≤ quad a z}
  have hu : IsCompact U := by
    refine (isCompact_closedBall _ _).inter_right ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun z => isClosed_le continuous_const (by
      simp only [quad, adj, ↓reduceIte, one_ne_zero]; fun_prop)
  have he (a) (ha : a ∈ U) :
      (∫ z in closedBall (0 : E) 1, kernel ν a z) = ∫ z, kernel ν a z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      image_eq_zero_of_notMem_tsupport (fun h => hz (kernel_support hν ha.2 h))
  have hc : ContinuousOn (fun a => ∫ z, kernel ν a z) U :=
    (continuous_parametric_integral_of_continuous (f := kernel ν) (μ := volume)
      (kernel_smooth ν).continuous (isCompact_closedBall (0 : E) 1)).continuousOn.congr
        (fun a ha => (he a ha).symm)
  by_cases hn : U.Nonempty
  · obtain ⟨a, ha, hl⟩ := hu.exists_isMinOn hn hc
    exact ⟨_, kernel_mass_pos hν ha.2, fun _ hb hb' => hl ⟨mem_closedBall_zero_iff.mpr hb,hb'⟩⟩
  · exact ⟨1,one_pos,fun b hb hb' => (hn ⟨b,mem_closedBall_zero_iff.mpr hb,hb'⟩).elim⟩

end RemovableSingularityLean.LocalGeometry.GraphBound
