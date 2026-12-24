/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From bounded second differences to an affine approximation

§2. On a segment subtract the symmetric secant slope.
At a maximum of the absolute error, reflect the closer endpoint through
the maximum point. This needs only a single second difference.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Metric Set
open scoped Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem energy_segment {s B : ℝ} (hs : 0 < s) {g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc (-s) s)) (hl : |g (-s)| ≤ B) (hr : |g s| ≤ B)
    (hz : ∀ t ∈ Icc (-s) s, ∀ h : ℝ, |h| ≤ s →
      |g (t+h) + g (t-h) - 2*g t| ≤ B) :
    ∀ t ∈ Icc (-s) s, |g t| ≤ 2*B := by
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -s ≤ s)) hc.abs
  suffices hh : |g t| ≤ 2*B from fun y hy => (hm hy).trans hh
  have bound (h) (hh : |h| ≤ s) (h1 : |g (t+h)| ≤ B) (h2 : |g (t-h)| ≤ |g t|) :
      |g t| ≤ 2*B := by
    have h3 := abs_le.mp (hz _ ht _ hh)
    have h4 := abs_le.mp h1
    have h5 := abs_le.mp h2
    rcases le_total 0 (g t) with hp | hp
    · rw [abs_of_nonneg hp] at h5 ⊢
      linarith
    · rw [abs_of_nonpos hp] at h5 ⊢
      linarith
  obtain ⟨ht1, ht2⟩ := ht
  rcases le_total 0 t with hp | hp
  · exact bound (s-t) (abs_le.mpr ⟨by linarith, by linarith⟩) (by simpa using hr)
      (hm ⟨by linarith, by linarith⟩)
  · exact bound (-s-t) (abs_le.mpr ⟨by linarith, by linarith⟩) (by simpa using hl)
      (hm ⟨by linarith, by linarith⟩)

/-- An affine approximation to the restriction of a Zygmund function
to a coordinate line. The scale times the slope stays bounded. -/
theorem graphbound_axis {x : Plane} {s M K : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    {G : Plane → ℝ} (hc : ∀ y ∈ closedBall x s, ContinuousAt G y)
    (hb : ∀ y ∈ closedBall x s, |G y| ≤ K)
    (hz : ∀ y ∈ closedBall x s, ∀ h : Plane, ‖h‖ ≤ s →
      |G (y+h) + G (y-h) - 2*G y| ≤ M * ‖h‖) (i : Fin 2) :
    ∃ c : ℝ, |c| * s ≤ K ∧ ∀ t : ℝ, |t| ≤ s →
      |G (x + t • e i) - G x - c*t| ≤ 2*(M*s) := by
  let f := fun t : ℝ => G (x + t • e i)
  have he (t : ℝ) : ‖t • e i‖ = |t| := by
    rw [norm_smul, (e).orthonormal.1 i, mul_one, Real.norm_eq_abs]
  have hm (t : ℝ) (ht : t ∈ Icc (-s) s) : x + t • e i ∈ closedBall x s := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, he]
    exact abs_le.mpr ht
  let c := (f s - f (-s)) / (2*s)
  have hce : c * (2*s) = f s - f (-s) := div_mul_cancel₀ _ (by positivity)
  have hcb : |c| * s ≤ K := by
    have h := (abs_sub _ _).trans (add_le_add (hb _ (hm s ⟨by linarith, le_rfl⟩))
      (hb _ (hm (-s) ⟨le_rfl, by linarith⟩)))
    have hh := congrArg abs hce
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*s)] at hh
    change |f s - f (-s)| ≤ _ at h
    linarith
  let g := fun t => f t - G x - c*t
  have hgc : ContinuousOn g (Icc (-s) s) := by
    intro t ht
    have he' : ContinuousAt (fun z : ℝ => x + z • e i) t := by fun_prop
    have hf : ContinuousAt f t := (hc _ (hm t ht)).comp (f := fun z : ℝ => x + z • e i) he'
    exact ((hf.sub continuousAt_const).sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hgz (t) (ht : t ∈ Icc (-s) s) (h : ℝ) (hh : |h| ≤ s) :
      |g (t+h) + g (t-h) - 2*g t| ≤ M*s := by
    have h0 := hz _ (hm _ ht) (h • e i) (by rwa [he])
    rw [he, add_assoc, add_sub_assoc x, ← add_smul, ← sub_smul] at h0
    have heq : g (t+h) + g (t-h) - 2*g t = f (t+h) + f (t-h) - 2*f t := by unfold g; ring
    rw [heq]
    exact h0.trans (mul_le_mul_of_nonneg_left hh hM)
  have h0 := hgz 0 ⟨by linarith, hs.le⟩ s (le_of_eq (abs_of_pos hs))
  have hg0 : g 0 = 0 := by simp [g, f]
  rw [zero_add, zero_sub, hg0, mul_zero, sub_zero] at h0
  have heq : g (-s) = g s := by unfold g; linarith only [hce]
  rw [heq, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h0
  have hgs : |g s| ≤ M*s := by linarith [abs_nonneg (g s)]
  exact ⟨c, hcb, fun t ht => energy_segment hs hgc (by rwa [heq]) hgs hgz t (abs_le.mp ht)⟩

end RemovableSingularityLean.LocalGeometry
