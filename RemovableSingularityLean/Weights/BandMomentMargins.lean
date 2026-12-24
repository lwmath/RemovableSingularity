/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandDiskWindow
import RemovableSingularityLean.Weights.BandTransition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two transition regions for the test of the moment

§6 and §7. Leave a margin of one in log radius
and half the cutoff in the relative curvature radius. The regions
of nonzero derivative lie in the two sets charged in BandStepCosts.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Filter
open scoped ContDiff Topology

theorem band_moment_margins {M L : ℝ} {j : ℕ} (hM : 400*j+8 ≤ M) (hL : 0 < L) :
    ∃ a b : ℝ → ℝ, ContDiff ℝ 1 a ∧ ContDiff ℝ 1 b ∧
      (∀ r, a r ∈ Icc (0:ℝ) 1 ∧ |deriv a r| ≤ 4 ∧
        (a r ≠ 0 → M/2+100*j+1 < r ∧ r < 3*M/2-100*j-1) ∧
        (M/2+100*j+2 ≤ r → r ≤ 3*M/2-100*j-2 → a r = 1) ∧
        (|r-M| < M/4 → deriv a r = 0)) ∧
      (∀ d, b d ∈ Icc (0:ℝ) 1 ∧ |deriv b d| ≤ 4/L ∧
        (b d ≠ 0 → 3*L/2 < d) ∧ (2*L ≤ d → b d = 1) ∧
        (2*L < d → deriv b d = 0)) := by
  obtain ⟨f,hf,hm,hl,hr,hd⟩ := band_transition
  have hc : ContDiff ℝ 1 f := hf.of_le (by decide)
  have he (r) := (hc.differentiable one_ne_zero r).hasDerivAt
  have hu (r) : |deriv f r| ≤ 2 := by
    rw [abs_of_nonneg (hm.deriv_nonneg)]
    exact hd r
  have h (r) : f r ∈ Icc (0:ℝ) 1 := by
    constructor
    · rcases le_total r (-1) with hi|hi
      · exact (hl _ hi).symm.le
      exact (hl _ le_rfl).symm.le.trans (hm hi)
    rcases le_total 0 r with hi|hi
    · exact (hr _ hi).le
    exact (hm hi).trans (hr _ le_rfl).le
  let A := M/2+100*j+2
  let B := 3*M/2-100*j-2
  let a := fun r => f (r-A) * f (B-r)
  let b := fun d => f (2*d/L-4)
  have ha (r) (h₁ : A ≤ r) (h₂ : r ≤ B) : a r = 1 := by
    unfold a
    rw [hr _ (sub_nonneg.mpr h₁),hr _ (sub_nonneg.mpr h₂),one_mul]
  have hb (d) (hd : 2*L ≤ d) : b d = 1 := by
    apply hr
    exact sub_nonneg.mpr ((le_div_iff₀ hL).mpr (by linarith only [hd]))
  refine ⟨a,b,(hc.comp (contDiff_id.sub contDiff_const)).mul
    (hc.comp (contDiff_const.sub contDiff_id)),
    hc.comp (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const),?_,?_⟩
  · intro r
    have h₁ := h (r-A)
    have h₂ := h (B-r)
    refine ⟨⟨mul_nonneg h₁.1 h₂.1,(mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2⟩,
      ?_,?_,ha r,?_⟩
    · have h₃ := (he _).comp r ((hasDerivAt_id' r).sub_const A)
      have h₄ := (he _).comp r ((hasDerivAt_id' r).const_sub B)
      have heq : deriv a r = deriv f (r-A) * f (B-r) - f (r-A) * deriv f (B-r) := by
        rw [show a = (fun t => f (t-A)) * (fun t => f (B-t)) by funext t; rfl]
        simpa [Function.comp_def,sub_eq_add_neg] using (h₃.mul h₄).deriv
      rw [heq]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg h₁.1,abs_of_nonneg h₂.1]
      linarith only [(mul_le_of_le_one_right (abs_nonneg _) h₂.2).trans (hu (r-A)),
        (mul_le_of_le_one_left (abs_nonneg _) h₁.2).trans (hu (B-r))]
    · intro hh
      constructor
      · by_contra! hi
        have h₀ : r-A ≤ -1 := by unfold A;linarith
        exact hh (by simp [a,hl _ h₀])
      by_contra! hi
      have h₀ : B-r ≤ -1 := by unfold B;linarith
      exact hh (by simp [a,hl _ h₀])
    intro hh
    obtain ⟨hh₁,hh₂⟩ := abs_lt.mp hh
    have h₃ : A < r := by unfold A;linarith
    have h₄ : r < B := by unfold B;linarith
    have h₅ : a =ᶠ[𝓝 r] fun _ => 1 := by
      filter_upwards [lt_mem_nhds h₃,gt_mem_nhds h₄] with y hy hy'
      exact ha y hy.le hy'.le
    rw [h₅.deriv_eq,deriv_const]
  intro d
  refine ⟨h _,?_,?_,hb d,?_⟩
  · have hh := (he _).comp d ((((hasDerivAt_id' d).const_mul 2).div_const L).sub_const 4)
    have heq : deriv b d = deriv f (2*d/L-4)*(2/L) := by
      simpa [b,Function.comp_def] using hh.deriv
    rw [heq,abs_mul,abs_of_pos (by positivity : 0 < 2/L)]
    exact (mul_le_mul_of_nonneg_right (hu _) (by positivity : 0 ≤ 2/L)).trans_eq (by ring)
  · intro hh
    by_contra! hi
    have h₀ : 2*d/L-4 ≤ -1 := by
      have hu := (div_le_iff₀ hL).mpr (show 2*d ≤ 3*L by linarith only [hi])
      linarith
    exact hh (hl _ h₀)
  intro hh
  have h₀ : b =ᶠ[𝓝 d] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hh] with y hy using hb y hy.le
  rw [h₀.deriv_eq,deriv_const]

end RemovableSingularityLean.Weights
