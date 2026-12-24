/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHWeakRuleBase
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Pairing a weakly differentiable field with a moving covector

§2. Pass the vector identity to scalar components by applying
fixed continuous linear maps. Reassemble the result in the common
orthonormal basis of the graph domain.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {r : ℝ} {p : ℝ≥0∞} {v : E} {W G : E → E}
local notation "U" => ball (0 : E) r
local notation "K" => closedBall (0 : E) r

private theorem nh_weak_disk_component (hp : 1 ≤ p)
    (hW : ContinuousOn W K) (hG : MemLp G p (volume.restrict U))
    (hw : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, φ x • G x) = -(∫ x in U, D φ x v • W x)) (L : Dual) :
    nhWeakDisk r p v (L ∘ W) (L ∘ G) := by
  refine ⟨L.continuous.comp_continuousOn hW,L.comp_memLp' hG,?_⟩
  intro φ hφ hs ht
  have hd : ContinuousOn (fun x => D φ x v) K :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  have h := congrArg L (hw φ hφ hs ht)
  rw [map_neg, ← L.integral_comp_comm (jo_disk_integrable hp hG hφ.continuous.continuousOn),
    ← L.integral_comp_comm (jo_disk_integrable hp (jo_disk_memLp hW p) hd)] at h
  simpa only [Function.comp_apply, map_smul, smul_eq_mul] using h

private theorem nh_weak_disk_expand (P : Dual) (w : E) :
    P w = P (e 0) * (toDual ℝ E (e 0)) w + P (e 1) * (toDual ℝ E (e 1)) w := by
  conv_lhs => rw [← (e).sum_repr' w, map_sum]
  simp only [Fin.sum_univ_two, map_smul, smul_eq_mul, toDual_apply_apply, mul_comm]

theorem nh_weak_disk_pair {P : E → Dual} (hp : 1 ≤ p) (hP : ∀ x ∈ K, ContDiffAt ℝ 1 P x)
    (hW : ContinuousOn W K) (hG : MemLp G p (volume.restrict U))
    (hw : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, φ x • G x) = -(∫ x in U, D φ x v • W x)) :
    nhWeakDisk r p v (fun x => P x (W x)) (fun x => P x (G x) + D P x v (W x)) := by
  let L := fun i => toDual ℝ E (e i)
  let a := fun i x => P x (e i)
  have hc (i) (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (a i) x :=
    (hP x hx).clm_apply contDiffAt_const
  have he (i) (x) (hx : x ∈ K) : D (a i) x v = D P x v (e i) := by
    have h := ((hP x hx).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (e i) x)
    rw [show D (a i) x = _ from h.fderiv]
    simp
  have h (i) := nh_weak_disk_mul hp (nh_weak_disk_component hp hW hG hw (L i)) (hc i)
  obtain ⟨hc',hm,htest⟩ := nh_weak_disk_add hp (h 0) (h 1)
  have h₀ : (fun x => P x (W x)) =
      fun x => a 0 x * (L 0 ∘ W) x + a 1 x * (L 1 ∘ W) x :=
    funext fun x => nh_weak_disk_expand (P x) (W x)
  let T := fun x => a 0 x * (L 0 ∘ G) x + D (a 0) x v * (L 0 ∘ W) x +
    (a 1 x * (L 1 ∘ G) x + D (a 1) x v * (L 1 ∘ W) x)
  have h₁ (x) (hx : x ∈ U) : T x = P x (G x) + D P x v (W x) := by
    unfold T
    rw [he 0 x (ball_subset_closedBall hx), he 1 x (ball_subset_closedBall hx),
      nh_weak_disk_expand (P x) (G x), nh_weak_disk_expand (D P x v) (W x)]
    exact add_add_add_comm ..
  rw [h₀]
  refine ⟨hc',hm.ae_eq ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using h₁ x hx
  intro φ hφ hs ht
  refine Eq.trans ?_ (htest φ hφ hs ht)
  exact setIntegral_congr_fun measurableSet_ball fun x hx => congrArg (φ x * ·) (h₁ x hx).symm

end RemovableSingularityLean.LocalGeometry
