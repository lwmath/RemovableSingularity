/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Identification of weak derivatives on an overlap disk

§4. Differentiate a linear combination of tensor
entries whose coefficients are C¹ only on the overlap. Its two
representations can use different disks for the original weak tests.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set Topology Filter ContinuousLinearMap
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "B" => ball (0 : Plane)

variable {p : Plane} {r R : ℝ}
local notation "W" => ball p r
local notation "K" => closedBall p r

private theorem higher_overlap_mul {u g a : Plane → ℝ} (v : Plane) (hsub : W ⊆ B R)
    (hu : ContinuousOn u K) (hg : IntegrableOn g W)
    (ha : ∀ x ∈ K, ContDiffAt ℝ 1 a x)
    (hw : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, g x * ψ x) = -(∫ x in B R, u x * D ψ x v)) :
    let Z := fun x => g x * a x + u x * D a x v
    IntegrableOn Z W ∧ ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      (∫ x in W, Z x * φ x) = -(∫ x in W, u x * a x * D φ x v) := by
  intro Z
  have hk := isCompact_closedBall p r
  have hc : ContinuousOn a K := fun x hx => (ha x hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun x => D a x v) K := fun x hx =>
    (((ha x hx).fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hi : IntegrableOn Z W :=
    (hg.mul_continuousOn_of_subset hc measurableSet_ball hk ball_subset_closedBall).add
      (((hu.mul hd).integrableOn_compact hk).mono_set ball_subset_closedBall)
  refine ⟨hi,?_⟩
  intro φ hφ hs ht
  have ht' : tsupport (φ * a) ⊆ W := tsupport_mul_subset_left.trans ht
  have hψ : ContDiff ℝ 1 (φ * a) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ W
    · exact hφ.contDiffAt.mul (ha x (ball_subset_closedBall hx))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@ht' x) hx))
  have he := hw _ hψ hs.mul_right (ht'.trans hsub)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (mt (@ht' x) hx.2),mul_zero]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
        (fun x hx => by simp [fderiv_of_notMem_tsupport ℝ (mt (@ht' x) hx.2)])] at he
  have hi₀ := hg.mul_continuousOn_of_subset hψ.continuous.continuousOn
    measurableSet_ball hk ball_subset_closedBall
  have htst (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) : ContinuousOn (fun x => D f x v) K :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  have hi₁ : IntegrableOn (fun x => u x * D (φ * a) x v) W :=
    ((hu.mul (htst _ hψ)).integrableOn_compact hk).mono_set ball_subset_closedBall
  have hi₂ : IntegrableOn (fun x => u x * a x * D φ x v) W :=
    (((hu.mul hc).mul (htst _ hφ)).integrableOn_compact hk).mono_set ball_subset_closedBall
  have hi₃ := hi.mul_continuousOn_of_subset hφ.continuous.continuousOn
    measurableSet_ball hk ball_subset_closedBall
  rw [eq_neg_iff_add_eq_zero, ← integral_add hi₃ hi₂]
  rw [eq_neg_iff_add_eq_zero, ← integral_add hi₀ hi₁] at he
  refine Eq.trans (setIntegral_congr_fun measurableSet_ball ?_) he
  intro x hx
  simp only [Z,Pi.mul_apply,fderiv_mul (hφ.differentiable one_ne_zero x)
    ((ha x (ball_subset_closedBall hx)).differentiableAt one_ne_zero),
    add_apply, smul_apply, smul_eq_mul]
  ring

theorem higher_overlap_sum {ι : Type} [Fintype ι] {u g a : ι → Plane → ℝ} {d : Plane → ℝ}
    (v : Plane) (hsub : W ⊆ B R)
    (hu : ∀ i, ContinuousOn (u i) K) (hg : ∀ i, IntegrableOn (g i) W)
    (ha : ∀ i, ∀ x ∈ K, ContDiffAt ℝ 1 (a i) x)
    (hw : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, g i x * ψ x) = -(∫ x in B R, u i x * D ψ x v))
    (hd : IntegrableOn d W)
    (hwd : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      (∫ x in W, d x * φ x) = -(∫ x in W, (∑ i, u i x * a i x) * D φ x v)) :
    ∀ᵐ x ∂volume.restrict W, d x = ∑ i, (g i x * a i x + u i x * D (a i) x v) := by
  let Z := fun i x => g i x * a i x + u i x * D (a i) x v
  have hh (i) := higher_overlap_mul v hsub (hu i) (hg i) (ha i) (hw i)
  have hi : IntegrableOn (fun x => ∑ i, Z i x) W :=
    integrable_finsetSum _ (fun i _ => (hh i).1)
  have hf : LocallyIntegrableOn (fun x => d x - ∑ i, Z i x) W :=
    (hd.sub hi).locallyIntegrableOn
  rw [ae_restrict_iff' measurableSet_ball]
  refine (isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf ?_).mono
    fun _ hx hx' => sub_eq_zero.mp (hx hx')
  intro φ hφ hk ht
  have hφ' : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hc := isCompact_closedBall p r
  have hI {f : Plane → ℝ} (h : IntegrableOn f W) : IntegrableOn (fun x => f x * φ x) W :=
    h.mul_continuousOn_of_subset hφ.continuous.continuousOn measurableSet_ball hc
      ball_subset_closedBall
  have hJ (i) : IntegrableOn (fun x => u i x * a i x * D φ x v) W := by
    have ha' : ContinuousOn (a i) K := fun x hx => (ha i x hx).continuousAt.continuousWithinAt
    have hd' : ContinuousOn (fun x => D φ x v) K :=
      ((hφ'.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    exact ((((hu i).mul ha').mul hd').integrableOn_compact hc).mono_set ball_subset_closedBall
  have hz (x) (hx : x ∉ W) : φ x • (d x - ∑ i, Z i x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simp only [smul_eq_mul, mul_comm (φ _), sub_mul]
  rw [integral_sub (hI hd) (hI hi), sub_eq_zero, hwd φ hφ' hk ht]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hJ i),
    integral_finsetSum _ (fun i _ => hI (hh i).1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => ((hh i).2 φ hφ' hk ht).symm

end RemovableSingularityLean.OneSidedCurvature
