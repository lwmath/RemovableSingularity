/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHWeakRuleBase
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import RemovableSingularityLean.LocalGeometry.NHWeakRuleEstimate
import RemovableSingularityLean.LocalGeometry.NHWeakRuleMajor
import RemovableSingularityLean.LocalGeometry.NHWeakRulePair

/-!
# Weak differentiation of the normal height formula

For §2, the derivative of a height component is written as
a C¹ term plus a small coefficient times a moving pairing and a
scalar correction. Only the derivatives of the continuous fields
inside the parentheses require a weak interpretation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- The weak derivative is bounded linearly in b with a uniform
constant independent of all the fields and of the direction index. -/
theorem nh_weak_rule {r C : ℝ} {p : ℝ≥0∞}
    (hr : 0 < r) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hC : 0 < C) :
    ∃ J : ℝ, 0 < J ∧ ∀ b : ℝ, 0 < b →
    ∀ (j : Fin 2) (f a d : E → ℝ) (P : E → Dual) (W G : E → E) (B : E → ℝ),
      let U := ball (0 : E) r
      let K := closedBall (0 : E) r
      let μ := volume.restrict U
      (∀ x ∈ K, ContDiffAt ℝ 1 f x ∧ |f x| ≤ C*b ∧
        ContDiffAt ℝ 1 a x ∧ |a x| ≤ C*b ∧ ‖D a x‖ ≤ C*b ∧
        ContDiffAt ℝ 1 P x ∧ ‖P x‖ ≤ C ∧ ‖D P x‖ ≤ C ∧ ‖W x‖ ≤ C ∧ |d x| ≤ C) →
      ContinuousOn W K → ContinuousOn d K →
      MemLp G p μ → MemLp B p μ → lpNorm G p μ ≤ C → lpNorm B p μ ≤ C →
      (∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ x in U, φ x • G x) = -(∫ x in U, D φ x (e j) • W x) ∧
        (∫ x in U, φ x * B x) = -(∫ x in U, D φ x (e j) * d x)) →
      lpNorm (fun x => D f x (e j)) p μ ≤ C*b →
      ∃ T : E → ℝ, MemLp T p μ ∧ lpNorm T p μ ≤ J*b ∧
        ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (∫ x in U, φ x * T x) =
            -(∫ x in U, D φ x (e j) * (f x + a x * (P x (W x) - d x))) := by
  obtain ⟨J,hJ,hbound⟩ := nh_weak_rule_estimate hr hp hp' hC
  refine ⟨J,hJ,?_⟩
  intro b hb j f a d P W G B U K μ hc hW hd hG hB hG' hB' hw hf'
  have hf := nh_weak_disk_classical (e j) p (fun x hx => (hc x hx).1)
  have hP := nh_weak_disk_pair hp (fun x hx => (hc x hx).2.2.2.2.2.1) hW hG
    (v := e j) (fun φ hφ hs ht => (hw φ hφ hs ht).1)
  have hd' : nhWeakDisk r p (e j) d B :=
    ⟨hd,hB,fun φ hφ hs ht => (hw φ hφ hs ht).2⟩
  have hh := nh_weak_disk_mul hp (nh_weak_disk_sub hp hP hd')
    (fun x hx => (hc x hx).2.2.1)
  have ht := nh_weak_disk_add hp hf hh
  let T := fun x => D f x (e j) +
    (a x * (P x (G x) + D P x (e j) (W x) - B x) + D a x (e j) * (P x (W x) - d x))
  refine ⟨T,ht.2.1,?_,ht.2.2⟩
  apply hbound b hb T (fun x => D f x (e j)) G B ht.2.1 hf.2.1 hG hB hf' hG' hB'
  intro x hx
  obtain ⟨_,_,_,ha,hda,_,hp₀,hdp,hw₀,hd₀⟩ := hc x (ball_subset_closedBall hx)
  apply nh_weak_rule_major hC hb ha _ hp₀ _ hw₀ hd₀
  · simpa only [Real.norm_eq_abs, (e).orthonormal.1 j, mul_one] using
      (D a x).le_of_opNorm_le hda (e j)
  · simpa only [(e).orthonormal.1 j, mul_one] using
      (D P x).le_of_opNorm_le hdp (e j)

end RemovableSingularityLean.LocalGeometry
