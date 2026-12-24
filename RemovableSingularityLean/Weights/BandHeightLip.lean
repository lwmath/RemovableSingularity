/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHWeakRuleBase
import RemovableSingularityLean.LocalGeometry.LogGapApprox
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-!
# Compact Lipschitz tests for the weak disk derivatives

§6. The truncated coefficients of the labels
can have corners. Smooth the test rather than differentiating the
coefficient twice.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {r : ℝ} {q : ℝ≥0∞}
local notation "K" => closedBall (0:Plane) r
local notation "U" => ball (0:Plane) r
local notation "μ" => volume.restrict (ball (0:Plane) r)

theorem band_height_lip_product {a u : Plane → ℝ} {C : ℝ≥0}
    (ha : LipschitzOnWith C a K) (hu : ∀ x ∈ K, ContDiffAt ℝ 1 u x) :
    ∃ B, LipschitzOnWith B (fun x => a x * u x) K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  intro x hx
  let G := fun z => (a z,u z)
  have hc : ContinuousWithinAt G K x :=
    (ha.continuousOn x hx).prodMk (hu x hx).continuousAt.continuousWithinAt
  have hm : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) (G x) :=
    contDiffAt_fst.mul contDiffAt_snd
  obtain ⟨A,t,ht,hA⟩ := hm.exists_lipschitzOnWith
  obtain ⟨B,s,hs,hB⟩ := (hu x hx).exists_lipschitzOnWith
  refine ⟨A * max C B, (K ∩ s) ∩ G ⁻¹' t,
    inter_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)) (hc ht),?_⟩
  have hG : LipschitzOnWith (max C B) G ((K ∩ s) ∩ G ⁻¹' t) :=
    (ha.mono (show (K ∩ s) ∩ G ⁻¹' t ⊆ K from fun _ hy => hy.1.1)).prodMk
      (hB.mono (fun _ hy => hy.1.2))
  exact hA.comp hG (fun _ hy => hy.2)

private theorem band_height_lip_limit {η : ℕ → Plane → ℝ} {ψ f : Plane → ℝ}
    (hf : IntegrableOn f U) (hc : ∀ n, Continuous (η n))
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => η n x) atTop (𝓝 (ψ x)))
    (C : ℝ) (hb : ∀ n x, ‖η n x‖ ≤ C) :
    Tendsto (fun n => ∫ x in U, η n x * f x) atTop (𝓝 (∫ x in U, ψ x * f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖f x‖)
    (fun n => (hc n).aestronglyMeasurable.mul hf.1) (hf.norm.const_mul C) ?_ ?_
  · intro n
    exact Eventually.of_forall fun x => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _))
  · filter_upwards [hl] with x hx using hx.mul tendsto_const_nhds

theorem band_height_lip_test {f g ψ : Plane → ℝ} {v : Plane}
    (hp : 1 ≤ q) (hw : nhWeakDisk r q v f g)
    (hs : HasCompactSupport ψ) (ht : tsupport ψ ⊆ U)
    (hl : ∃ C, LipschitzOnWith C ψ U) :
    (∫ x in U, ψ x * g x) = -(∫ x in U, D ψ x v * f x) := by
  have hc : HasCompactSupport ((U).domRestrict ψ) := by
    have hk : IsCompact ((Subtype.val : U → Plane) ⁻¹' tsupport ψ) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hs
      · exact fun x hx => ⟨⟨x, ht hx⟩, rfl⟩
    exact HasCompactSupport.of_support_subset_isCompact hk fun x hx =>
      subset_closure (show x.val ∈ Function.support ψ from hx)
  obtain ⟨η,k,C,M,hk,hks,_,hη,hlim⟩ :=
    exists_gap_test_approx isOpen_ball (show μ ≤ (volume : Measure Plane) from Measure.restrict_le_self).absolutelyContinuous
      hc hl
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h₁ := band_height_lip_limit (η := η) (ψ := ψ) (MemLp.integrable hp hw.2.1)
    (fun n => (hη n).2.1.continuous) (hlim.mono fun _ hx => hx.1) M
    (fun n => (hη n).2.2.2.2)
  have h₂ := band_height_lip_limit (η := fun n x => D (η n) x v) (ψ := fun x => D ψ x v)
    (MemLp.integrable hp (jo_disk_memLp hw.1 q))
    (fun n => ((hη n).2.1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hlim.mono fun _ hx => ((apply ℝ ℝ v).continuous.tendsto _).comp hx.2) (C * ‖v‖)
    (fun n x => ((D (η n) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hη n).2.2.2.1) (norm_nonneg _)))
  refine tendsto_nhds_unique h₁ (h₂.neg.congr' ?_)
  refine Eventually.of_forall fun n => Eq.symm (hw.2.2 _ (hη n).2.1 ?_ ((hη n).2.2.1.trans hks))
  exact IsCompact.of_isClosed_subset hk (isClosed_tsupport _) (hη n).2.2.1

end RemovableSingularityLean.Weights

/-!
## Multiplying a weak derivative by a Lipschitz coefficient

The derivative is evaluated almost everywhere along the graph.
-/

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {r : ℝ} {q : ℝ≥0∞}
local notation "K" => closedBall (0:Plane) r
local notation "U" => ball (0:Plane) r
local notation "μ" => volume.restrict (ball (0:Plane) r)

theorem band_height_lip_mul {f g a : Plane → ℝ} {v : Plane} {C : ℝ≥0}
    (hp : 1 ≤ q) (hw : nhWeakDisk r q v f g)
    (ha : LipschitzOnWith C a K) (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ a x) :
    nhWeakDisk r q v (fun x => a x * f x)
      (fun x => a x * g x + D a x v * f x) := by
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hm : MemLp (fun x => D a x v) ∞ μ := by
    refine MemLp.of_bound (measurable_fderiv_apply_const ℝ a v).aestronglyMeasurable
      (C * ‖v‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact ((D a x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset (isOpen_ball.mem_nhds hx)
        ball_subset_closedBall) ha) (norm_nonneg _))
  have hl : MemLp (fun x => a x * g x + D a x v * f x) q μ :=
    ((jo_disk_memLp ha.continuousOn ∞).smul hw.2.1 (r := q)).add
      (hm.smul (jo_disk_memLp hw.1 q))
  refine ⟨ha.continuousOn.mul hw.1,hl,?_⟩
  intro ψ hψ hs ht
  obtain ⟨B,hB⟩ := band_height_lip_product ha (u := ψ) (fun _ _ => hψ.contDiffAt)
  have he := band_height_lip_test (ψ := a * ψ) hp hw hs.mul_left
    (tsupport_mul_subset_right.trans ht) ⟨B,hB.mono ball_subset_closedBall⟩
  have hi : IntegrableOn (fun x => ψ x * (a x * g x + D a x v * f x)) U :=
    jo_disk_integrable hp hl hψ.continuous.continuousOn
  have hi' : IntegrableOn (fun x => D ψ x v * (a x * f x)) U :=
    jo_disk_integrable (h := fun x => D ψ x v) hp
      (jo_disk_memLp (ha.continuousOn.mul hw.1) q)
      (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)
  have hi₀ : IntegrableOn (fun x => (a * ψ) x * g x) U :=
    jo_disk_integrable (h := a * ψ) hp hw.2.1 hB.continuousOn
  have hi₁ : IntegrableOn (fun x => D (a * ψ) x v * f x) U := by
    have hm' : MemLp (fun x => D (a * ψ) x v) ∞ μ := by
      refine MemLp.of_bound (measurable_fderiv_apply_const ℝ (a * ψ) v).aestronglyMeasurable
        (B * ‖v‖) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact ((D (a * ψ) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset (isOpen_ball.mem_nhds hx)
          ball_subset_closedBall) hB) (norm_nonneg _))
    exact MemLp.integrable hp (hm'.smul (jo_disk_memLp hw.1 q))
  rw [eq_neg_iff_add_eq_zero, ← integral_add hi hi']
  refine Eq.trans ?_ (eq_neg_iff_add_eq_zero.mp he)
  rw [← integral_add hi₀ hi₁]
  apply integral_congr_ae
  filter_upwards [hd] with x hx
  simp only [Pi.mul_apply, fderiv_mul hx (hψ.differentiable one_ne_zero x),
    add_apply, smul_apply, smul_eq_mul]
  ring

end RemovableSingularityLean.Weights
