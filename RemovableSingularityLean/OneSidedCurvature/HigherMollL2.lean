/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Square-integrable convergence for local smoothing

§4. The square of a mollification is bounded by the
mollification of the square. These latter functions have the same
total integral, and converge almost everywhere to the square.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory Set Filter
open scoped Convolution Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "L" => ContinuousLinearMap.lsmul ℝ ℝ

variable {g : Plane → ℝ}

private theorem higher_moll_sq_le (b : ContDiffBump (0 : Plane)) (hg : Integrable g)
    (hg₂ : Integrable (fun x => g x ^ 2)) (x : Plane) :
    ((b.normed volume ⋆ g) x) ^ 2 ≤ (b.normed volume ⋆ (fun y => g y ^ 2)) x := by
  let k := b.normed volume
  let a := (k ⋆ g) x
  have hk : Integrable k := b.integrable_normed
  have hi : Integrable (fun y => k y * g (x - y)) :=
    b.hasCompactSupport_normed.convolutionExists_left (L) b.continuous_normed
      hg.locallyIntegrable x
  have hi₂ : Integrable (fun y => k y * g (x - y) ^ 2) :=
    b.hasCompactSupport_normed.convolutionExists_left (L) b.continuous_normed
      hg₂.locallyIntegrable x
  have h : 0 ≤ ∫ y, (k y * g (x - y) ^ 2 + k y * a ^ 2) - 2 * a * (k y * g (x - y)) := by
    refine integral_nonneg fun y => ?_
    change 0 ≤ k y * g (x - y) ^ 2 + k y * a ^ 2 - 2 * a * (k y * g (x - y))
    have hk' : 0 ≤ k y := b.nonneg_normed y
    nlinarith only [mul_nonneg hk' (sq_nonneg (g (x - y) - a))]
  have hk' : ∫ y, k y = 1 := b.integral_normed
  have ha : ∫ y, k y * g (x - y) = a := rfl
  have hi₃ : Integrable (fun y => k y * g (x - y) ^ 2 + k y * a ^ 2) :=
    hi₂.add (hk.mul_const _)
  rw [integral_sub hi₃ (hi.const_mul _),
    integral_add hi₂ (hk.mul_const _), integral_const_mul, integral_mul_const, hk', ha] at h
  change a ^ 2 ≤ ∫ y, k y * g (x - y) ^ 2
  linarith only [h]

private theorem higher_moll_varying_bound {F U : ℕ → Plane → ℝ} {M : Plane → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) (hU : ∀ n, Integrable (U n))
    (hM : Integrable M) (hM₀ : ∀ x, 0 ≤ M x)
    (hbound : ∀ n x, 0 ≤ F n x ∧ F n x ≤ U n x)
    (hint : ∀ n, ∫ x, U n x = ∫ x, M x)
    (hlim : ∀ᵐ x, Tendsto (fun n => U n x - F n x) atTop (𝓝 (M x))) :
    (∀ n, Integrable (F n)) ∧ Tendsto (fun n => ∫ x, F n x) atTop (𝓝 0) := by
  have hi (n) : Integrable (F n) := by
    refine (hU n).mono' (hF n) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hbound n x).1]
    exact (hbound n x).2
  let V := fun n x => min (U n x - F n x) (M x)
  have hv (n) : Integrable (V n) := ((hU n).sub (hi n)).inf hM
  have ht : Tendsto (fun n => ∫ x, V n x) atTop (𝓝 (∫ x, M x)) := by
    refine tendsto_integral_of_dominated_convergence M (fun n => (hv n).aestronglyMeasurable)
      hM (fun n => Eventually.of_forall fun x => ?_) ?_
    · have hp : 0 ≤ V n x := le_min (sub_nonneg.mpr (hbound n x).2) (hM₀ x)
      rw [Real.norm_of_nonneg hp]
      exact min_le_right _ _
    · filter_upwards [hlim] with x hx
      simpa only [min_self] using hx.min (tendsto_const_nhds (x := M x))
  refine ⟨hi, squeeze_zero (fun n => integral_nonneg fun x => (hbound n x).1)
    (g := fun n => (∫ x, M x) - ∫ x, V n x) ?_ ?_⟩
  · intro n
    have hv' : (∫ x, V n x) ≤ ∫ x, U n x - F n x :=
      integral_mono (hv n) ((hU n).sub (hi n)) (fun _ => min_le_left _ _)
    rw [integral_sub (hU n) (hi n), hint] at hv'
    exact le_sub_comm.mp hv'
  · simpa only [sub_self] using (tendsto_const_nhds (x := ∫ x, M x)).sub ht

/-- Smoothing an integrable, square-integrable function by normalized
bumps of bounded radius ratio converges strongly in L². -/
theorem higher_moll_l2 {b : ℕ → ContDiffBump (0 : Plane)}
    (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    (hr : ∀ n, (b n).rOut ≤ 2 * (b n).rIn)
    (hg : Integrable g) (hg₂ : Integrable (fun x => g x ^ 2)) :
    let F := fun n x => (((b n).normed volume ⋆ g) x - g x) ^ 2
    (∀ n, Integrable (F n)) ∧ Tendsto (fun n => ∫ x, F n x) atTop (𝓝 0) := by
  intro F
  let G := fun n => (b n).normed volume ⋆ g
  let H := fun n => (b n).normed volume ⋆ (fun x => g x ^ 2)
  let U := fun n x => 2 * (H n x + g x ^ 2)
  let M := fun x => 2 * (g x ^ 2 + g x ^ 2)
  have hi (n) : Integrable (G n) := (b n).integrable_normed.integrable_convolution (L) hg
  have hi₂ (n) : Integrable (H n) := (b n).integrable_normed.integrable_convolution (L) hg₂
  refine higher_moll_varying_bound (U := U) (M := M)
    (fun n => ((hi n).aestronglyMeasurable.sub hg.aestronglyMeasurable).pow 2)
    (fun n => ((hi₂ n).add hg₂).const_mul _) ((hg₂.add hg₂).const_mul _) ?_ ?_ ?_ ?_
  · exact fun x => mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro n x
    have h : G n x ^ 2 ≤ H n x := higher_moll_sq_le (b n) hg hg₂ x
    refine ⟨sq_nonneg _, ?_⟩
    change (G n x - g x) ^ 2 ≤ 2 * (H n x + g x ^ 2)
    nlinarith only [h, sq_nonneg (G n x + g x)]
  · intro n
    have he : ∫ x, H n x = ∫ x, g x ^ 2 := by
      unfold H
      rw [integral_convolution (L) (b n).integrable_normed hg₂, (b n).integral_normed,
        ContinuousLinearMap.lsmul_apply, one_smul]
    unfold U M
    rw [integral_const_mul, integral_add (hi₂ n) hg₂, he, integral_const_mul, integral_add hg₂ hg₂]
  · have hb' := Eventually.of_forall (f := atTop) hr
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      hb hb' hg.locallyIntegrable, ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      hb hb' hg₂.locallyIntegrable] with x h₁ h₂
    simpa only [sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero]
      using ((h₂.add (tendsto_const_nhds (x := g x ^ 2))).const_mul 2).sub
        ((h₁.sub (tendsto_const_nhds (x := g x))).pow 2)

end RemovableSingularityLean.OneSidedCurvature
