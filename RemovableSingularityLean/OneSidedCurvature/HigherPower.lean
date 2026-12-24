/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassGradient
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The power test for higher integrability

§4. A relative derivative on a surface need not be unique. Check
the power rule only on tangent vectors, then project. A scaled Young
inequality separates the test from the weighted curvature term.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set LocalGeometry
open scoped RealInnerProductSpace ContDiff

variable {S U : Set E3} {u : E3 → ℝ} {x : E3} {η p : ℝ}

/-- The chain rule after orthogonal projection to the tangent plane. -/
theorem higher_gradient_power (hs : embedded_surface S) (hx : x ∈ S)
    (hu : DifferentiableWithinAt ℝ u S x) (hp : 1 ≤ p) :
    gapBaseGradient S (fun y => u y ^ p) x =
      (p * u x ^ (p - 1)) • gapBaseGradient S u x := by
  have hf := (hs x hx).choose_spec
  obtain ⟨_, hn, _, ho⟩ := (gap_local_normal_eventually hf).self_of_nhds
  let n := gapLocalNormal (hs x hx).choose x
  rw [gapBaseGradient, gapBaseGradient, gapBaseNormal, dite_eq_left (hs x hx),
    NormedSpace.normalize_eq_self_of_norm_eq_one hn]
  have ha := hu.hasFDerivWithinAt.rpow_const (Or.inr hp)
  apply ext_inner_right ℝ
  intro v
  have ht : v - ⟪n,v⟫ • n ∈ tangentConeAt ℝ S x := by
    rw [gap_tangentConeAt_eq hx hf hn (fun z => (ho z).mp), SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]
  have he := ha.differentiableWithinAt.hasFDerivWithinAt.unique_on ha ht
  have hproj (w : E3 → ℝ) :
      ⟪gapTangentialGradient S n w x, v⟫ = fderivWithin ℝ w S x (v - ⟪n,v⟫ • n) := by
    rw [gapTangentialGradient, inner_sub_left, real_inner_smul_left, ← inner_gradientWithin_left,
      inner_sub_right, real_inner_smul_right, real_inner_comm _ n, mul_comm]
  rw [real_inner_smul_left, hproj, hproj]
  exact he

/-- Admissibility of the powered cutoff, including its zero set. -/
theorem higher_power_test (hη : 0 < η) (hu : ContDiff ℝ 1 u)
    (hk : HasCompactSupport u) (hU : tsupport u ⊆ U) (hn : ∀ x, 0 ≤ u x) :
    let ζ := fun x => u x ^ (1 + η / 2)
    ContDiff ℝ 1 ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧ ∀ x, 0 ≤ ζ x := by
  intro ζ
  have hp : 1 ≤ 1 + η / 2 := by linarith
  have ht : tsupport ζ ⊆ tsupport u :=
    tsupport_comp_subset (g := fun a : ℝ => a ^ (1 + η / 2))
      (Real.zero_rpow (by positivity)) u
  exact ⟨hu.rpow_const_of_le (m := 1) (by simpa using hp),
    IsCompact.of_isClosed_subset hk (isClosed_tsupport ζ) ht, ht.trans hU,
    fun x => Real.rpow_nonneg (hn x) _⟩

theorem higher_power_sq {a : ℝ} (ha : 0 ≤ a) (η : ℝ) :
    (a ^ (1 + η / 2)) ^ 2 = a ^ (2 + η) := by
  rw [← Real.rpow_mul_natCast ha]
  congr 1
  push_cast
  ring

private theorem higher_young_term {a b d T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < d) (hT : 0 < T) (ht : 4 * d ≤ T ^ 2) (hη : 0 < η) :
    d * a ^ η * b ^ 2 ≤ 1 / 4 * a ^ (2 + η) + d * T ^ η * b ^ (2 + η) := by
  have hr (c : ℝ) (hc : 0 ≤ c) : c ^ (2 + η) = c ^ 2 * c ^ η := by
    rw [Real.rpow_add' hc (by positivity : 2 + η ≠ 0), Real.rpow_two]
  rw [hr a ha, hr b hb]
  rcases le_total a (T * b) with h|h
  · have hm := Real.rpow_le_rpow ha h hη.le
    rw [Real.mul_rpow hT.le hb] at hm
    apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ ≤ d * (T ^ η * b ^ η) * b ^ 2 := by gcongr
      _ = _ := by ring
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hsq : 4 * d * b ^ 2 ≤ a ^ 2 := by
      refine (mul_le_mul_of_nonneg_right ht (sq_nonneg b)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h 2
    have hm := mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg ha η)
    linarith only [hm]

private theorem higher_power_bound (hη : 0 < η) (hη' : η < 1)
    (hs : embedded_surface S) (hx : x ∈ S)
    (hu : DifferentiableWithinAt ℝ u S x) (hn : 0 ≤ u x) :
    let ζ := fun y => u y ^ (1 + η / 2)
    ‖gapBaseGradient S ζ x‖ ^ 2 + ζ x ^ 2 ≤
      4 * u x ^ η * (‖gapBaseGradient S u x‖ ^ 2 + u x ^ 2) := by
  dsimp only
  rw [higher_gradient_power hs hx hu (by linarith : 1 ≤ 1 + η / 2), norm_smul,
    Real.norm_of_nonneg (by positivity), add_sub_cancel_left, mul_pow, mul_pow,
    ← Real.rpow_mul_natCast hn, show η / 2 * ↑(2 : ℕ) = η by push_cast; ring,
    higher_power_sq hn, Real.rpow_add_of_nonneg hn (by norm_num) hη.le, Real.rpow_two]
  have hp : (1 + η / 2) ^ 2 ≤ 4 := by nlinarith
  rw [mul_add]
  exact add_le_add (by gcongr) (by nlinarith [mul_nonneg (Real.rpow_nonneg hn η) (sq_nonneg (u x))])

/-- The factor on the error term is uniform over all surfaces and tests.
The first term will be absorbed into the left-hand integral. -/
theorem higher_young {A D : ℝ} (hA : 0 < A) (hD : 0 < D) (hη : 0 < η) (hη' : η < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S : Set E3} {u : E3 → ℝ} {x : E3} {k : ℝ},
      let q := 2 + η
      let ζ := fun y => u y ^ (1 + η / 2)
      embedded_surface S → x ∈ S → DifferentiableWithinAt ℝ u S x → 0 ≤ u x → 0 ≤ k →
      A * ((D * k) ^ η * (‖gapBaseGradient S ζ x‖ ^ 2 + ζ x ^ 2)) ≤
        1 / 2 * (k ^ q * u x ^ q) + B * (‖gapBaseGradient S u x‖ ^ q + u x ^ q) := by
  let d := A * D ^ η * 4
  let T := 4 * d + 1
  have hd : 0 < d := by unfold d; positivity
  have hT : 0 < T := by unfold T; positivity
  have ht : 4 * d ≤ T ^ 2 := by unfold T; nlinarith
  refine ⟨d * T ^ η, by positivity, ?_⟩
  intro S u x k q ζ hs hx hu hn hk
  let g := ‖gapBaseGradient S u x‖
  have hg := higher_young_term (mul_nonneg hk hn) (norm_nonneg (gapBaseGradient S u x))
    hd hT ht hη
  have hv := higher_young_term (mul_nonneg hk hn) hn hd hT ht hη
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (higher_power_bound hη hη' hs hx hu hn) (Real.rpow_nonneg (by positivity : 0 ≤ D * k) η))
    hA.le).trans ?_
  calc
    _ = d * (k * u x) ^ η * g ^ 2 + d * (k * u x) ^ η * u x ^ 2 := by
      rw [Real.mul_rpow hD.le hk, Real.mul_rpow hk hn]
      unfold d g
      ring
    _ ≤ _ := by
      rw [← Real.mul_rpow hk hn]
      unfold g q
      linarith only [hg, hv]

end RemovableSingularityLean.OneSidedCurvature
