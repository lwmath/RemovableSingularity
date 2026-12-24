/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.EndpointByParts
public import RemovableSingularityLean.OrderedLine.EndpointSquareFunction
public import RemovableSingularityLean.OrderedLine.HalfCellMaximal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction of the right-entry estimate to the square function

Appendix. We recover the whole right
contribution before averaging in the mass coordinate, so averaging over
the left half of each cell suffices. This makes the discrete maximal
theorem applicable. The resulting bound is uniform in the bias off
the finite exceptional set.
-/

public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {s : Finset ℝ} {m k : ℝ → ℝ} {x ξ L J θ θmin C₀ C₁ : ℝ} {u : Bias}

/-- The uniform upper bound for the sum of the dyadic costs. -/
@[expose] noncomputable def costBound (C₀ C₁ θmin : ℝ) : ℝ :=
  2 * (3 * C₀ + 2 * C₀ * (1 + C₁ / θmin)) + 2

/-- Coefficient for the squared norm. Its two terms have orders
`J^(-2/3)` and `J^(-1)`, respectively. -/
@[expose] noncomputable def edgeFactor (K B : ℝ) : ℝ :=
  2 * ((6 * K * B ^ 2) ^ (1 / 3 : ℝ)) ^ 2 + 64 * K

theorem edgeFactor_nonneg {K : ℝ} (hK : 0 ≤ K) (B : ℝ) : 0 ≤ edgeFactor K B := by
  unfold edgeFactor
  positivity

private theorem combine_bounds {A D K M B Q : ℝ} (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hA : ‖A‖ ^ 3 ≤ 3 * K * (2 * M) * B ^ 2 * Q)
    (hD : D ^ 2 ≤ K * 32 * Q) :
    (A + D) ^ 2 ≤ edgeFactor K B * (M ^ 2 + Q) := by
  let W := M ^ 2 + Q
  let c := (6 * K * B ^ 2) ^ (1 / 3 : ℝ)
  have hW : 0 ≤ W := by unfold W; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c ^ 3 = 6 * K * B ^ 2 := by
    unfold c
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hmw : M ≤ √W := by
    rw [← Real.sqrt_sq hM]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hQ)
  have hqw : Q ≤ W := le_add_of_nonneg_left (sq_nonneg _)
  have hA' : ‖A‖ ≤ c * √W := by
    refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
    rw [mul_pow, he, pow_succ (√W), Real.sq_sqrt hW]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hqw hmw hM hW)
      (by positivity : 0 ≤ 6 * K * B ^ 2)
    linarith only [h, hA]
  have hA'' := pow_le_pow_left₀ (norm_nonneg A) hA' 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hW] at hA''
  have hD' := hD.trans (mul_le_mul_of_nonneg_left hqw (by positivity))
  change (A + D) ^ 2 ≤ (2 * c ^ 2 + 64 * K) * W
  linarith only [hA'', hD', sq_nonneg (A - D)]

variable (hm : ∀ z ∈ s, 0 < m z) (hu : ∀ x ∈ s, Set.InjOn (fun z => entryTime x z u) s)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1) (hK : ∀ v, k v ≤ C₀ / J)
    (hder : (∫ t, ‖deriv k t‖) ≤ C₀ / J) (hJ : 1 ≤ J) (hC : 0 ≤ C₁)
    (hθ : 0 < θmin) (hmin : θmin ≤ θ) (T : WithTop ℝ)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ x ∈ s, ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → x < z →
      ‖Y u x y - Y u x z‖ ≤ C₁ * |log (|y - x| / |z - x|)|)

include hm hu hk hs hp hone hK hder hJ hC hθ hmin hY hLip in
theorem rightEdge_sq_le_on_half (Z : ℝ → E) (hx : x ∈ s)
    (hξ : ξ ∈ Set.Ioo (massStart s m x) (massStart s m x + m x / 2)) :
    ∃ I : Finset ℤ, rightEdge s m k θ T Y Z u x ^ 2 ≤
      edgeFactor (C₀ / J) (costBound C₀ C₁ θmin) *
        (forwardMax s m Z x ^ 2 + ∑ j ∈ I, dyadicOsc (massStep s m Z) ξ j ^ 2) := by
  have hξ' : ξ ∈ Set.Ioo (massStart s m x) (massStart s m x + m x) :=
    ⟨hξ.1, by linarith only [hξ.2, hm x hx]⟩
  have hM := forwardMax_nonneg s m Z x
  have hK' := (hp 0).trans (hK 0)
  obtain ⟨I, h₁⟩ := integral_edgePartOne_cube_le hm hx hξ' (hu x hx) hk hs hp hone hK hder
    hJ hC hθ hmin T Y (hY x hx) (hLip x hx) Z (mul_nonneg (by norm_num) hM)
    (fun _ hd => integral_massStep_forward_le hm hx Z (Set.Ioo_subset_Icc_self hξ) hd)
  obtain ⟨a, b, h₂⟩ := rightPartTwo_sq_le hm hx hξ' (hu x hx) T hk.continuous hs hp hone
    (hθ.trans_le hmin) hK Y (hY x hx) Z
  let W := fun j => dyadicOsc (massStep s m Z) ξ j ^ 2
  refine ⟨I ∪ Icc a b, ?_⟩
  rw [← rightEdgeAtMass_eq hm hx (hu x hx) hξ' hk.continuous,
    (rightEdgeAtMass_eq_integral_add hm hx hξ' hk.continuous θ T Y Z u).2]
  refine combine_bounds hK' hM (sum_nonneg fun _ _ => sq_nonneg _) ?_ ?_
  · exact h₁.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (f := W) subset_union_left (fun _ _ _ => sq_nonneg _))
      (by positivity))
  · exact h₂.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (f := W) subset_union_right (fun _ _ _ => sq_nonneg _))
      (by positivity))

/-- The nonnegative square function, written as a sum of squares. -/
@[expose] noncomputable def dyadicSquares (f : ℝ → E) (ξ : ℝ) : ℝ≥0∞ :=
  ∑' j : ℤ, ENNReal.ofReal (dyadicOsc f ξ j ^ 2)

theorem lintegral_dyadicSquares {f : ℝ → E} (hf : ∀ a b, IntervalIntegrable f volume a b) :
    (∫⁻ ξ, dyadicSquares f ξ) =
      ∑' j : ℤ, eLpNorm (fun ξ => dyadicOsc f ξ j) 2 volume ^ 2 := by
  unfold dyadicSquares
  rw [lintegral_tsum (fun i =>
    ((measurable_dyadicOsc hf i).pow_const 2).ennreal_ofReal.aemeasurable)]
  refine tsum_congr fun j => ?_
  have hg := (measurable_dyadicOsc hf j).aestronglyMeasurable (μ := volume)
  rw [← ENNReal.rpow_natCast,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg]
  have he : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [he, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ))]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [ENNReal.rpow_natCast, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]

private noncomputable def leftHalf (s : Finset ℝ) (m : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  Set.Ioo (massStart s m x) (massStart s m x + m x / 2)

private theorem integrate_constant_half (A : ℝ) :
    (∫⁻ _ in leftHalf s m x, ENNReal.ofReal (2 * A ^ 2)) =
      ENNReal.ofReal (m x * A ^ 2) := by
  rw [lintegral_const, Measure.restrict_apply_univ, leftHalf, volume_Ioo, add_sub_cancel_left,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

include hm in
private theorem leftHalf_disjoint : (s : Set ℝ).PairwiseDisjoint (leftHalf s m) := by
  have he (x : ℝ) (hx : x ∈ s) (y : ℝ) (hxy : x < y) : Disjoint (leftHalf s m x)
      (leftHalf s m y) := by
    refine Set.disjoint_left.mpr fun t ht ht' => ?_
    have h := massStart_add_le hm hx hxy
    linarith only [h, hm x hx, ht.2, ht'.1]
  intro x hx y hy hne
  exact hne.lt_or_gt.elim (he x hx y) (fun h => (he y hy x h).symm)

include hm hu hk hs hp hone hK hder hJ hC hθ hmin hY hLip in
private theorem rightEdge_sq_cell (Z : ℝ → E) (hx : x ∈ s) :
    ENNReal.ofReal (m x * rightEdge s m k θ T Y Z u x ^ 2) ≤
      ENNReal.ofReal (edgeFactor (C₀ / J) (costBound C₀ C₁ θmin)) *
      (ENNReal.ofReal (m x * forwardMax s m Z x ^ 2) +
        2 * ∫⁻ ξ in leftHalf s m x, dyadicSquares (massStep s m Z) ξ) := by
  let R := rightEdge s m k θ T Y Z u x
  let D := edgeFactor (C₀ / J) (costBound C₀ C₁ θmin)
  let M := forwardMax s m Z x
  let f := massStep s m Z
  have hD : 0 ≤ D := edgeFactor_nonneg ((hp 0).trans (hK 0)) _
  have hle (ξ : ℝ) (hξ : ξ ∈ leftHalf s m x) :
      ENNReal.ofReal (2 * R ^ 2) ≤ ENNReal.ofReal D *
        (ENNReal.ofReal (2 * M ^ 2) + 2 * dyadicSquares f ξ) := by
    obtain ⟨I, hI⟩ := rightEdge_sq_le_on_half hm hu hk hs hp hone hK hder hJ hC hθ hmin T
      Y hY hLip Z hx hξ
    have hh : 2 * R ^ 2 ≤ D * (2 * M ^ 2 + 2 * ∑ j ∈ I, dyadicOsc f ξ j ^ 2) := by
      change R ^ 2 ≤ D * (M ^ 2 + ∑ j ∈ I, dyadicOsc f ξ j ^ 2) at hI
      linarith only [hI]
    refine (ENNReal.ofReal_le_ofReal hh).trans ?_
    rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2) (q := ∑ j ∈ I, dyadicOsc f ξ j ^ 2),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    norm_num only [ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (add_le_add_right (mul_le_mul_right (sum_le_tsum I) _) _) _
  have hh : (∫⁻ _ in leftHalf s m x, ENNReal.ofReal (2 * R ^ 2)) ≤
      ∫⁻ ξ in leftHalf s m x, ENNReal.ofReal D *
        (ENNReal.ofReal (2 * M ^ 2) + 2 * dyadicSquares f ξ) :=
    lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hle)
  rw [integrate_constant_half, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left measurable_const, integrate_constant_half,
    lintegral_const_mul' _ _ (by norm_num)] at hh
  exact hh

include hm hu hk hs hp hone hK hder hJ hC hθ hmin hY hLip in
/-- Uniform right-entry estimate in the original measure, reduced to
the sum in `l:osc`. The right side has no maximal function, variation
or auxiliary weight. -/
theorem sum_sq_rightEdge_le (Z : ℝ → E) :
    ENNReal.ofReal (∑ x ∈ s, m x * rightEdge s m k θ T Y Z u x ^ 2) ≤
      ENNReal.ofReal (edgeFactor (C₀ / J) (costBound C₀ C₁ θmin)) *
        (ENNReal.ofReal (16 * ∑ x ∈ s, m x * ‖Z x‖ ^ 2) +
          2 * ∑' j : ℤ, eLpNorm (fun ξ => dyadicOsc (massStep s m Z) ξ j) 2 volume ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _))]
  refine le_trans (sum_le_sum (fun x hx =>
    rightEdge_sq_cell hm hu hk hs hp hone hK hder hJ hC hθ hmin T Y hY hLip Z hx)) ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _)),
    ← lintegral_biUnion_finset (leftHalf_disjoint hm) (fun _ _ => measurableSet_Ioo),
    ← lintegral_dyadicSquares (fun _ _ => (integrable_massStep s m Z).intervalIntegrable)]
  exact mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal (sum_sq_forwardMax_le hm Z))
    (mul_le_mul_right (lintegral_mono' (Measure.restrict_le_self) le_rfl) _)) _

end RemovableSingularityLean.OrderedLine
