/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Packing estimates for exceptional centers

For `l:exception` we sum a positive kernel in the center variable.
On a fixed scale we group consecutive atoms on each side of the
observation point. We then sum the scales geometrically, starting at
the smallest radius still present. Both sums are finite inductions.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}

variable {θmin : ℝ} (hm : ∀ z ∈ s, 0 < m z) (hne : s.Nonempty)
  (hθ : 0 < θ) (hθ' : θ ≤ 1)

/-- The spatial part of the packing kernel, measured in units of the
radius of the center `x`. -/
@[expose] noncomputable def spatialFactor (R : ℝ → ℝ) (θ L z x : ℝ) : ℝ :=
  exp (L + θ * log (R x) - |x - z| / (4 * R x))

/-- The extra factor summing the scales larger than the radius at `z`. -/
@[expose] noncomputable def packingKernel (R : ℝ → ℝ) (θ L z x : ℝ) : ℝ :=
  exp (-(θ / 4) * (log (R x) - log (R z))) * spatialFactor R θ L z x

/-- Geometric series on one side of the observation point. -/
@[expose] noncomputable def spatialConstant : ℝ :=
  exp (2 * log 2) / (1 - exp (-(1 / 16)))

theorem spatialConstant_pos : 0 < spatialConstant :=
  div_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))

private theorem geometric_factor {b d : ℝ} (hb : b < 0) :
    d + d / (1 - exp b) * exp b = d / (1 - exp b) := by
  have he : 0 < 1 - exp b := sub_pos.mpr (exp_lt_one_iff.mpr hb)
  field_simp
  ring

include hm hne hθ in
theorem symmetricMass_lt_of_lt_radius (hr : 0 < r) (ha : r < symmetricRadius s m θ L x) :
    symmetricMass s m x r < exp (-L - θ * log r) := by
  have hh : symmetricMass s m x r * r ^ θ < exp (-L) := by
    by_contra! h
    exact ha.not_ge ((symmetricRadius_le_iff hm hne hθ _ _ _).mpr ⟨hr, h⟩)
  rw [exp_sub, lt_div_iff₀ (exp_pos _), mul_comm θ, ← rpow_def_of_pos hr]
  exact hh

include hm hne hθ hθ' in
private theorem spatial_block {A : Finset ℝ} {a z : ℝ} (hA : A ⊆ s)
    (hr : 0 < r) (ha : 0 ≤ a) (hx : r ≤ symmetricRadius s m θ L x)
    (hb : ∀ y ∈ A, |x - y| ≤ r / 2)
    (hd : ∀ y ∈ A, a ≤ |y - z|) (hR : ∀ y ∈ A, symmetricRadius s m θ L y ≤ 2 * r) :
    (∑ y ∈ A, m y * spatialFactor (symmetricRadius s m θ L) θ L z y) ≤
      exp (2 * log 2) * exp (-(a / (8 * r))) := by
  let R := symmetricRadius s m θ L
  let M := exp (L + θ * log (2 * r) - a / (8 * r))
  have hs : (∑ y ∈ A, m y) ≤ symmetricMass s m x (r / 2) :=
    sum_le_sum_of_subset_of_nonneg (fun y hy => mem_filter.mpr ⟨hA hy, hb y hy⟩)
      fun y hy _ => (hm y (mem_filter.mp hy).1).le
  have hm' := hs.trans (symmetricMass_lt_of_lt_radius hm hne hθ (by positivity)
    (lt_of_lt_of_le (by linarith only [hr]) hx)).le
  calc
    _ ≤ ∑ y ∈ A, m y * M := by
      refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hm y (hA hy)).le
      have hy' := symmetricRadius_pos hm hne hθ L y
      have hden : 4 * R y ≤ 8 * r := by unfold R; linarith only [hR y hy]
      exact sub_le_sub (add_le_add_right
        (mul_le_mul_of_nonneg_left (log_le_log hy' (hR y hy)) hθ.le) _)
        ((div_le_div_of_nonneg_left ha (by unfold R; positivity) hden).trans
          (div_le_div_of_nonneg_right (hd y hy) (by unfold R; positivity)))
    _ ≤ exp (-L - θ * log (r / 2)) * M := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hm' (exp_pos _).le
    _ ≤ _ := by
      unfold M
      rw [← exp_add, ← exp_add, exp_le_exp,
        log_div hr.ne' (by norm_num : (2 : ℝ) ≠ 0), log_mul (by norm_num : (2 : ℝ) ≠ 0) hr.ne']
      linarith only [mul_le_of_le_one_left (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hθ']

include hm hne hθ hθ' in
private theorem spatial_side (z : ℝ) (hr : 0 < r) (A : Finset ℝ) (hA : A ⊆ s)
    (hside : ∀ x ∈ A, ∀ y ∈ A, |x - z| ≤ |y - z| → |x - y| = |y - z| - |x - z|)
    (hR : ∀ y ∈ A, symmetricRadius s m θ L y ∈ Set.Icc r (2 * r))
    (a : ℝ) (ha : 0 ≤ a) (hd : ∀ y ∈ A, a ≤ |y - z|) :
    (∑ y ∈ A, m y * spatialFactor (symmetricRadius s m θ L) θ L z y) ≤
      spatialConstant * exp (-(a / (8 * r))) := by
  induction A using Finset.strongInductionOn generalizing a with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]
      exact mul_nonneg spatialConstant_pos.le (exp_pos _).le
    obtain ⟨x, hx, hmin⟩ := A.exists_min_image (fun y => |y - z|) h
    let B := A.filter (fun y => |x - y| ≤ r / 2)
    have hB : B ⊆ A := filter_subset _ _
    have hb : B.Nonempty := ⟨x, mem_filter.mpr ⟨hx,
      by rw [sub_self, abs_zero]; positivity⟩⟩
    have hc := spatial_block hm hne hθ hθ' (hB.trans hA) hr ha (hR x hx).1
      (fun _ hy => (mem_filter.mp hy).2) (fun y hy => hd y (hB hy))
      (fun y hy => (hR y (hB hy)).2)
    have hsub : A \ B ⊆ A := sdiff_subset
    have hd' : ∀ y ∈ A \ B, a + r / 2 ≤ |y - z| := by
      intro y hy
      obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
      have hh : r / 2 < |x - y| := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hy, h⟩))
      linarith only [hside x hx y hy (hmin y hy), hd x hx, hh]
    have hi := ih _ (sdiff_ssubset hB hb) (hsub.trans hA)
      (fun p hp q hq => hside p (hsub hp) q (hsub hq)) (fun p hp => hR p (hsub hp))
      _ (by positivity) hd'
    rw [← sum_sdiff hB, add_comm]
    refine (add_le_add hc hi).trans_eq ?_
    have he : -((a + r / 2) / (8 * r)) = -(1 / 16) + -(a / (8 * r)) := by
      field_simp
      ring
    rw [he, exp_add, ← mul_assoc, ← add_mul, spatialConstant, geometric_factor (by norm_num)]

include hm hne hθ hθ' in
theorem sum_spatialFactor_le (z : ℝ) (hr : 0 < r) {A : Finset ℝ} (hA : A ⊆ s)
    (hR : ∀ y ∈ A, symmetricRadius s m θ L y ∈ Set.Icc r (2 * r)) :
    (∑ y ∈ A, m y * spatialFactor (symmetricRadius s m θ L) θ L z y) ≤
      2 * spatialConstant := by
  have hh {B : Finset ℝ} (hb : B ⊆ A)
      (h : ∀ x ∈ B, ∀ y ∈ B, |x - z| ≤ |y - z| → |x - y| = |y - z| - |x - z|) :
      (∑ y ∈ B, m y * spatialFactor (symmetricRadius s m θ L) θ L z y) ≤ spatialConstant := by
    simpa only [zero_div, neg_zero, exp_zero, mul_one] using spatial_side hm hne hθ hθ' z hr B
      (hb.trans hA) h (fun y hy => hR y (hb hy)) 0 le_rfl (fun _ _ => abs_nonneg _)
  rw [← sum_filter_add_sum_filter_not A (fun x => x ≤ z), two_mul]
  refine add_le_add (hh (filter_subset _ _) ?_) (hh (filter_subset _ _) ?_)
  · intro x hx y hy h
    rw [abs_of_nonpos (sub_nonpos.mpr (mem_filter.mp hx).2),
      abs_of_nonpos (sub_nonpos.mpr (mem_filter.mp hy).2)] at h ⊢
    rw [abs_of_nonneg (by linarith only [h] : 0 ≤ x - y)]
    ring
  · intro x hx y hy h
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge (mem_filter.mp hx).2)),
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge (mem_filter.mp hy).2))] at h ⊢
    rw [abs_of_nonpos (by linarith only [h] : x - y ≤ 0)]
    ring

/-- Geometric series across all larger radii. -/
@[expose] noncomputable def scaleConstant (θmin : ℝ) : ℝ :=
  2 * spatialConstant / (1 - exp (-(θmin / 4) * log 2))

private theorem scale_exponent_neg (hmin : 0 < θmin) : -(θmin / 4) * log 2 < 0 :=
  mul_neg_of_neg_of_pos (by linarith only [hmin]) (log_pos (by norm_num))

theorem scaleConstant_pos (hmin : 0 < θmin) : 0 < scaleConstant θmin :=
  div_pos (mul_pos two_pos spatialConstant_pos)
    (sub_pos.mpr (exp_lt_one_iff.mpr (scale_exponent_neg hmin)))

include hm hne hθ hθ' in
theorem sum_packingKernel_geometric (hmin : 0 < θmin) (hlo : θmin ≤ θ)
    (z : ℝ) (A : Finset ℝ) (hA : A ⊆ s) (r : ℝ) (hr : 0 < r)
    (hR : ∀ x ∈ A, r ≤ symmetricRadius s m θ L x) :
    (∑ x ∈ A, m x * packingKernel (symmetricRadius s m θ L) θ L z x) ≤
      scaleConstant θmin * exp (-(θ / 4) * (log r - log (symmetricRadius s m θ L z))) := by
  let R := symmetricRadius s m θ L
  let F := fun t => exp (-(θ / 4) * (log t - log (R z)))
  have hF {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : F b ≤ F a :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (sub_le_sub_right (log_le_log ha hab) _) (by linarith only [hθ]))
  induction A using Finset.strongInductionOn generalizing r with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]
      exact mul_nonneg (scaleConstant_pos hmin).le (exp_pos _).le
    obtain ⟨x, hx, hlow⟩ := A.exists_min_image R h
    let a := R x
    have ha : 0 < a := hr.trans_le (hR x hx)
    let B := A.filter (fun y => R y ≤ 2 * a)
    have hB : B ⊆ A := filter_subset _ _
    have hb : B.Nonempty := ⟨x, mem_filter.mpr ⟨hx, show a ≤ 2 * a by linarith only [ha]⟩⟩
    have hU : (∑ y ∈ B, m y * packingKernel R θ L z y) ≤ 2 * spatialConstant * F a := by
      have hh := sum_spatialFactor_le hm hne hθ hθ' z ha (hB.trans hA)
        (L := L) (fun y hy => ⟨hlow y (hB hy), (mem_filter.mp hy).2⟩)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (show 0 ≤ F a from (exp_pos _).le))
      rw [sum_mul]
      refine sum_le_sum fun y hy => ?_
      change m y * (F (R y) * spatialFactor R θ L z y) ≤ _
      rw [mul_comm (F (R y)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hF ha (hlow y (hB hy)))
        (mul_nonneg (hm y (hA (hB hy))).le (exp_pos _).le)
    have hsub : A \ B ⊆ A := sdiff_subset
    have hi := ih _ (sdiff_ssubset hB hb) (hsub.trans hA) (2 * a) (by positivity)
      (fun y hy => le_of_not_ge (fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hsub hy, h⟩)))
    have hd : F (2 * a) ≤ exp (-(θmin / 4) * log 2) * F a := by
      unfold F
      rw [← exp_add, exp_le_exp, log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne']
      linarith only [mul_le_mul_of_nonneg_right hlo (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    rw [← sum_sdiff hB, add_comm]
    refine (add_le_add hU (hi.trans (mul_le_mul_of_nonneg_left hd
      (scaleConstant_pos hmin).le))).trans ?_
    rw [← mul_assoc, ← add_mul, scaleConstant, geometric_factor (scale_exponent_neg hmin)]
    exact mul_le_mul_of_nonneg_left (hF hr (hR x hx)) (scaleConstant_pos hmin).le

include hm hne hθ hθ' in
/-- Uniform column bound for the packing kernel above half the
observation radius. -/
theorem sum_packingKernel_le (hmin : 0 < θmin) (hlo : θmin ≤ θ) (L z : ℝ) :
    let R := symmetricRadius s m θ L
    (∑ x ∈ s with R z ≤ 2 * R x, m x * packingKernel R θ L z x) ≤ 2 * scaleConstant θmin := by
  intro R
  have hz : 0 < R z := symmetricRadius_pos hm hne hθ L z
  have h := sum_packingKernel_geometric hm hne hθ hθ' hmin hlo z
    (s.filter fun x => R z ≤ 2 * R x) (filter_subset _ _) (R z / 2) (by positivity)
    (L := L) (fun x hx => show R z / 2 ≤ R x by linarith only [(mem_filter.mp hx).2])
  refine h.trans ?_
  rw [mul_comm (2 : ℝ) (scaleConstant θmin)]
  refine mul_le_mul_of_nonneg_left ?_ (scaleConstant_pos hmin).le
  change exp (-(θ / 4) * (log (R z / 2) - log (R z))) ≤ 2
  rw [← le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2), log_div hz.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_right (show θ ≤ 4 by linarith only [hθ'])
    (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

end RemovableSingularityLean.OrderedLine
