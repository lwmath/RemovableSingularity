/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Directional weak derivatives on an interior disk

§2. Keep the compactly supported C¹ tests of the graph estimate
as well as the actual Lᵖ representatives. Multiplication by a C¹ scalar
coefficient is valid up to the boundary of the disk.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

variable {r : ℝ} {p : ℝ≥0∞} {v : E} {f g h k : E → ℝ}
local notation "U" => ball (0 : E) r
local notation "K" => closedBall (0 : E) r

/-- Weak derivative in direction v of a continuous scalar field. -/
@[expose] def nhWeakDisk (r : ℝ) (p : ℝ≥0∞) (v : E) (f g : E → ℝ) : Prop :=
  ContinuousOn f (closedBall 0 r) ∧ MemLp g p (volume.restrict (ball 0 r)) ∧
  ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
    (∫ x in ball 0 r, φ x * g x) = -(∫ x in ball 0 r, D φ x v * f x)

theorem nh_weak_disk_classical (v : E) (p : ℝ≥0∞) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    nhWeakDisk r p v f (fun x => D f x v) := by
  refine ⟨fun x hx => (hf x hx).continuousAt.continuousWithinAt, jo_disk_memLp ?_ p, ?_⟩
  · intro x hx
    have h := (hf x hx).fderiv_right (m := 0) (by decide)
    exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  · exact fun _ hφ hs ht => jo_disk_ibp (fun x hx => hf x (ball_subset_closedBall hx)) v hφ hs ht

theorem nh_weak_disk_add (hp : 1 ≤ p) (hf : nhWeakDisk r p v f g)
    (hh : nhWeakDisk r p v h k) :
    nhWeakDisk r p v (fun x => f x + h x) (fun x => g x + k x) := by
  refine ⟨hf.1.add hh.1,hf.2.1.add hh.2.1,?_⟩
  intro φ hφ hs ht
  have hc := hφ.continuous.continuousOn (s := K)
  have hd : ContinuousOn (fun x => D φ x v) K :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  have hint {F G : E → ℝ} (hF : MemLp F p (volume.restrict U)) (hG : ContinuousOn G K) :
      IntegrableOn (fun x => G x * F x) U := jo_disk_integrable hp hF hG
  simp only [mul_add]
  rw [integral_add (hint hf.2.1 hc) (hint hh.2.1 hc),
    integral_add (hint (jo_disk_memLp hf.1 p) hd) (hint (jo_disk_memLp hh.1 p) hd),
    hf.2.2 _ hφ hs ht, hh.2.2 _ hφ hs ht, neg_add]

theorem nh_weak_disk_neg (hf : nhWeakDisk r p v f g) :
    nhWeakDisk r p v (fun x => -f x) (fun x => -g x) := by
  refine ⟨hf.1.neg,hf.2.1.neg,?_⟩
  intro φ hφ hs ht
  simp only [mul_neg, integral_neg, hf.2.2 _ hφ hs ht]

theorem nh_weak_disk_sub (hp : 1 ≤ p) (hf : nhWeakDisk r p v f g)
    (hh : nhWeakDisk r p v h k) :
    nhWeakDisk r p v (fun x => f x - h x) (fun x => g x - k x) := by
  simp only [sub_eq_add_neg]
  exact nh_weak_disk_add hp hf (nh_weak_disk_neg hh)

theorem nh_weak_disk_mul (hp : 1 ≤ p) (hf : nhWeakDisk r p v f g)
    (hh : ∀ x ∈ K, ContDiffAt ℝ 1 h x) :
    nhWeakDisk r p v (fun x => h x * f x)
      (fun x => h x * g x + D h x v * f x) := by
  have ht := jo_weak_product hp v hf.1 hf.2.1 hh (by
    intro φ hφ hs ht
    simpa only [mul_comm] using hf.2.2 φ hφ hs ht)
  refine ⟨(show ContinuousOn h K from
    fun x hx => (hh x hx).continuousAt.continuousWithinAt).mul hf.1,?_⟩
  simpa only [smul_eq_mul, mul_comm] using ht

end RemovableSingularityLean.LocalGeometry
