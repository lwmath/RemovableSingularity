/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonOperator
public import RemovableSingularityLean.RemovalCriteria.ComparisonLift
public import RemovableSingularityLean.RemovalCriteria.SlideDisks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# From planar Dirichlet solutions to comparison disks

§3. Lift each solution constantly along the axis. Recover the
ambient flux equation and check the radius where the coefficients are
evaluated, including for nonzero height parameters.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e₂" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1
local notation "B" => ball (0 : E3) 1
local notation "D" => ball (0 : Plane) 1
local notation "K" => closedBall (0 : Plane) 1

variable {F : E3 → E3 → ℝ} {h d : ℝ} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
  {u : ℝ → Plane → ℝ}

theorem comparison_disks_of_planar
    (hh : ∀ y ∈ B, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hsmall : |h| < 1 / 4) (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hc : ContinuousOn (Function.uncurry u) (I ×ˢ K))
    (hu : ∀ s ∈ I, ∀ y ∈ K, |u s y - s| ≤ 1 / 4)
    (ht : ∀ s ∈ J, ∀ y ∈ K, 1 / 2 ≤ deriv (fun t => u t y) s)
    (he : ∀ s ∈ J, ∀ y ∈ D,
      let L := i.toContinuousLinearMap
      let p := gradient (u s) y
      ContDiffAt ℝ 2 (u s) y ∧ ‖fderiv ℝ (u s) y‖ ≤ 1 ∧
        ‖fderiv ℝ (fderiv ℝ (u s)) y‖ ≤ d ∧
        (∑ j, ∑ k, comparisonA F h n L y (u s y) p j k *
          fderiv ℝ (fderiv ℝ (u s)) y (e₂ j) (e₂ k)) = comparisonB F h n L y (u s y) p) :
    comparisonDisks (fun x => F (h • x)) n (fun s z => u s (i.toContinuousLinearMap.adjoint z)) d := by
  let L := i.toContinuousLinearMap.adjoint
  have heq (z : E3) (hz : ⟪n,z⟫ = 0) : i (L z) = z := by
    rw [white_projection_split hn hi z, hz, zero_smul, sub_zero]
  have hK (z : E3) (hz : ⟪n,z⟫ = 0) (hz' : ‖z‖ ≤ 1) : L z ∈ K :=
    mem_closedBall_zero_iff.mpr (by rw [← i.norm_map, heq z hz]; exact hz')
  refine ⟨?_, fun s hs z hz hz' => hu s hs _ (hK z hz hz'),
    fun s hs z hz hz' => ht s hs _ (hK z hz hz'), ?_⟩
  · exact hc.comp (f := fun q : ℝ × E3 => (q.1, L q.2))
      (continuous_fst.prodMk (L.continuous.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1, hK _ hq.2.1 hq.2.2⟩)
  intro s hs z hz hz'
  obtain ⟨y, rfl⟩ := (hi _).mp hz
  rw [i.norm_map] at hz'
  have hy : y ∈ D := mem_ball_zero_iff.mpr hz'
  obtain ⟨hcu, hu₁, hu₂, hEq⟩ := he s hs y hy
  obtain ⟨hcv, hv₁, hv₂⟩ := comparison_lift_bounds (i := i) hcu
  refine ⟨hcv, hv₁.trans hu₁, hv₂.trans hu₂, ?_⟩
  have hpos : h • (i y + u s y • n) ∈ B := by
    have hab := abs_le.mp (hu s (Ioo_subset_Icc_self hs) y (ball_subset_closedBall hy))
    have hbound : |u s y| ≤ 5 / 4 := abs_le.mpr (by constructor <;> linarith [hs.1, hs.2])
    have hnorm := norm_add_le (i y) (u s y • n)
    rw [i.norm_map, norm_smul, hn, Real.norm_eq_abs, mul_one] at hnorm
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (show ‖i y + u s y • n‖ ≤ 3 by linarith)
      (abs_nonneg h)).trans_lt (by linarith)
  have heq' : graphHeight n (fun z => u s (L z)) = fun z => ⟪n, z⟫ - u s (L z) := by
    funext w
    unfold graphHeight
    rw [← white_projection_split hn hi w]
    simp only [L, comparison_left_inverse]
  rw [heq']
  simp only [L, comparison_left_inverse]
  exact (comparison_planar_iff hn hi hcu hh hF hpos).mpr hEq

/-- Use the very same parametrized circle as the cylindrical trace. -/
theorem comparison_disks_of_trace {j : ℂ →ₗᵢ[ℝ] E3} {a : Circle → ℝ}
    (hh : ∀ y ∈ B, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hsmall : |h| < 1 / 4) (hn : ‖n‖ = 1) (hj : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, j z = w)
    (hb : ∀ s ∈ I, ∀ w : Circle, u s (Complex.orthonormalBasisOneI.repr w.val) = a w + s)
    (hc : ContinuousOn (Function.uncurry u) (I ×ˢ K))
    (hu : ∀ s ∈ I, ∀ y ∈ K, |u s y - s| ≤ 1 / 4)
    (ht : ∀ s ∈ J, ∀ y ∈ K, 1 / 2 ≤ deriv (fun t => u t y) s)
    (he : ∀ s ∈ J, ∀ y ∈ D,
      let L := (j.comp Complex.orthonormalBasisOneI.repr.symm.toLinearIsometry).toContinuousLinearMap
      let p := gradient (u s) y
      ContDiffAt ℝ 2 (u s) y ∧ ‖fderiv ℝ (u s) y‖ ≤ 1 ∧
        ‖fderiv ℝ (fderiv ℝ (u s)) y‖ ≤ d ∧
        (∑ j, ∑ k, comparisonA F h n L y (u s y) p j k *
          fderiv ℝ (fderiv ℝ (u s)) y (e₂ j) (e₂ k)) = comparisonB F h n L y (u s y) p) :
    ∃ v : ℝ → E3 → ℝ, comparisonDisks (fun x => F (h • x)) n v d ∧
      (∀ s ∈ I, ∀ w : Circle, v s (j w.val) = a w + s) ∧
      ∀ w : Circle, v 0 (j w.val) = a w := by
  let R := Complex.orthonormalBasisOneI.repr
  let i := j.comp R.symm.toLinearIsometry
  have hi (w : E3) : ⟪n, w⟫ = 0 ↔ ∃ z, i z = w := by
    rw [hj]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨R z, congrArg j (R.symm_apply_apply z)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨R.symm z, rfl⟩
  let v := fun s z => u s (i.toContinuousLinearMap.adjoint z)
  have heq (s) (hs : s ∈ I) (w : Circle) : v s (j w.val) = a w + s := by
    have hw : i (R w.val) = j w.val := congrArg j (R.symm_apply_apply w.val)
    unfold v
    rw [← hw, comparison_left_inverse]
    exact hb s hs w
  refine ⟨v, comparison_disks_of_planar hh hF hsmall hn hi hc hu ht he, heq, fun w => ?_⟩
  simpa only [add_zero] using heq 0 (by constructor <;> norm_num) w

end RemovableSingularityLean.RemovalCriteria
