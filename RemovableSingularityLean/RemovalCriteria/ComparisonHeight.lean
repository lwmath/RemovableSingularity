/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Uniform dependence on the height of the comparison disk

§3. The unscaled vertical displacement is r = ht. Compactness
of the height interval makes the substitution uniform, and differentiation
in t introduces a factor h in the displacement direction.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Set

variable {P : Type*} [NormedAddCommGroup P]

/-- Every neighborhood condition on the independent displacement holds
simultaneously for all heights in the closed unit interval. -/
theorem comparison_height_eventually {a : P} {p : P × ℝ × ℝ → Prop}
    (hp : ∀ᶠ x in 𝓝 (a, 0, 0), p x) :
    ∀ᶠ q in 𝓝 (a, (0 : ℝ)), ∀ t : ℝ, |t| ≤ 1 → p (q.1, q.2, q.2 * t) := by
  have h : ∀ᶠ q in 𝓝 (a, (0 : ℝ)), ∀ t ∈ Icc (-1 : ℝ) 1, p (q.1, q.2, q.2 * t) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro t _
    let F := fun z : (P × ℝ) × ℝ => (z.1.1, z.1.2, z.1.2 * z.2)
    have hc : Continuous F :=
      continuous_fst.fst.prodMk (continuous_fst.snd.prodMk (continuous_fst.snd.mul continuous_snd))
    have ht : Tendsto F (𝓝 ((a, 0), t)) (𝓝 (a, 0, 0)) := by
      simpa only [F, zero_mul] using hc.tendsto ((a, 0), t)
    exact ht.eventually hp
  exact h.mono fun _ hq t ht => hq t (abs_le.mp ht)

variable [NormedSpace ℝ P]

/-- A C¹ correction vanishing at the base parameters and its height
derivative are uniformly small after substituting r = ht. -/
theorem comparison_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : P} {f : (P × ℝ × ℝ) → E} (hf : ContDiffAt ℝ 1 f (a, 0, 0))
    (h0 : f (a, 0, 0) = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q in 𝓝 (a, (0 : ℝ)), ∀ t : ℝ, |t| ≤ 1 →
      ‖f (q.1, q.2, q.2 * t)‖ < ε ∧
      ∃ v : E, HasDerivAt (fun s => f (q.1, q.2, q.2 * s)) v t ∧ ‖v‖ < ε := by
  let V := fun x : P × ℝ × ℝ => ((0 : P), (0 : ℝ), x.2.1)
  have hV : Continuous V :=
    continuous_const.prodMk (continuous_const.prodMk continuous_snd.fst)
  have hd : ContinuousAt (fun x => fderiv ℝ f x (V x)) (a, 0, 0) :=
    (hf.continuousAt_fderiv one_ne_zero).clm_apply hV.continuousAt
  have hsmall : ∀ᶠ x in 𝓝 (a, 0, 0), ContDiffAt ℝ 1 f x ∧ ‖f x‖ < ε ∧
      ‖fderiv ℝ f x (V x)‖ < ε := by
    refine (hf.eventually (by decide)).and ((hf.continuousAt.norm.eventually
      (gt_mem_nhds ?_)).and (hd.norm.eventually (gt_mem_nhds ?_)))
    · change ‖f (a, 0, 0)‖ < ε
      rwa [h0, norm_zero]
    · change ‖fderiv ℝ f (a, 0, 0) 0‖ < ε
      rwa [map_zero, norm_zero]
  filter_upwards [comparison_height_eventually hsmall] with q hq t ht
  obtain ⟨hc, hval, hder⟩ := hq t ht
  have hline : HasDerivAt (fun s : ℝ => (q.1, q.2, q.2 * s)) ((0 : P), 0, q.2) t := by
    simpa only [mul_one] using (hasDerivAt_const t q.1).prodMk
      ((hasDerivAt_const t q.2).prodMk ((hasDerivAt_id' t).const_mul q.2))
  exact ⟨hval, _, (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hline, hder⟩

end RemovableSingularityLean.RemovalCriteria
