/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTGradCenter
import RemovableSingularityLean.LocalGeometry.DTGradScale
import RemovableSingularityLean.LocalGeometry.DTGradPick
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Planar interior gradient estimate for a sheet difference

§2. The lower order terms only enter through a pointwise
bound. Select a disk about a point where the gradient is large,
then normalize the height and the gradient simultaneously. The
centered difference estimate excludes the resulting unit gradient.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- Interior gradient bound on disks of radius at most one.
The constant is uniform in the center, radius, height and solution. -/
theorem dt_gradient {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Plane → Mat) (v : Plane → ℝ) (x : Plane) (r B : ℝ),
      0 < r → r ≤ 1 → 0 < B →
      (∀ y ∈ ball x r, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball x r, |v y| ≤ B) →
      (∀ y ∈ ball x r, ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ K) →
      (∀ y ∈ ball x r, ∀ z : Plane,
        ν * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * z i * z j) →
      (∀ y ∈ ball x r,
        |∑ i, ∑ j, A y i j * D (D v) y (e i) (e j)| ≤ K * (|v y| + ‖D v y‖)) →
      (∀ y ∈ ball x r, ∀ z ∈ ball x r, ∀ i j, |A y i j - A z i j| ≤ K * dist y z) →
      ‖D v x‖ * r ≤ C * B := by
  let H := 2 + 3 * K
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨δ,hδ,hδ',hdrop⟩ := dt_gradient_drop hν hH
  obtain ⟨L,hL,hpick⟩ := dt_gradient_pick
  refine ⟨L/δ,by positivity,?_⟩
  intro A v x r B hr hr' hB hv hb ha he hf hl
  by_contra! hbig
  let c := δ / B
  have hc : 0 < c := div_pos hδ hB
  have hb' : L < c * (r * ‖D v x‖) := by
    unfold c
    rw [div_mul_eq_mul_div, lt_div_iff₀ hB]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hδ] at hbig
    linarith only [hbig]
  obtain ⟨a,s,hs,hs',hone,hsel⟩ := hpick v x r c hr hr' hc hv hb'
  let α := fun z => a + s • z
  let w := fun z => c * v (α z)
  have hsub (z) (hz : z ∈ ball (0 : Plane) 1) : α z ∈ ball x r := (hsel z hz).1
  have hheight (z) (hz : z ∈ ball (0 : Plane) 1) : c * |v (α z)| ≤ δ := by
    refine (mul_le_mul_of_nonneg_left (hb _ (hsub z hz)) hc.le).trans ?_
    exact le_of_eq (div_mul_cancel₀ _ hB.ne')
  have hw (z) : ‖D w z‖ = c * (s * ‖D v (α z)‖) := by
    rw [(dt_gradient_scale v a c s).1 z]
    exact (norm_smul_of_nonneg hc.le (s • D v (α z))).trans
      (congrArg (c * ·) (norm_smul_of_nonneg hs.le (D v (α z))))
  have hK' : K ≤ H := by unfold H; linarith
  have hsmall : ‖D w 0‖ ≤ 1 / 2 := by
    apply hdrop (fun z => A (α z)) w
    · intro z hz
      exact contDiffAt_const.mul ((hv _ (hsub z hz)).comp (f := α) z
        (contDiffAt_const.add (contDiffAt_id.const_smul s)))
    · intro z hz
      unfold w
      rw [abs_mul, abs_of_pos hc]
      exact hheight z hz
    · intro z hz
      rw [hw]
      exact (hsel z hz).2.trans (by unfold H; linarith)
    · intro z hz i j
      exact ⟨(ha _ (hsub z hz) i j).1, (ha _ (hsub z hz) i j).2.trans hK'⟩
    · exact fun z hz => he _ (hsub z hz)
    · intro z hz
      exact (dt_gradient_trace hK hc hs hs' v a z (A (α z))
        ((hheight z hz).trans hδ') (hsel z hz).2 (hf _ (hsub z hz))).trans
          (by unfold H; linarith)
    · intro y hy z hz i j
      refine (hl _ (hsub y hy) _ (hsub z hz) i j).trans ?_
      apply mul_le_mul hK' _ dist_nonneg hH.le
      unfold α
      rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hs.le]
      exact mul_le_of_le_one_left dist_nonneg hs'
  rw [hw, show α 0 = a by simp [α], hone] at hsmall
  norm_num at hsmall

end RemovableSingularityLean.LocalGeometry
