/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxWronskian
public import RemovableSingularityLean.OneSidedCurvature.MassJacobi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Jacobi derivative on a ray from a high-curvature center

§7. Use the centers from the earlier small-radius
estimate. If Q is the central curvature, the inner scale is c/Q
and the outer scale is the ray length bound T. Beyond half the inner
scale, the curvature radius d is at most (1 + 2/c) times the radial
parameter. Apply the Wronskian estimate on the final c d/4 of the ray.
All constants are fixed by the core fraction c.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set IntrinsicFlux OneSidedCurvature

variable {j m K κ d : ℝ → ℝ} {R Q c : ℝ}

private theorem full_turn_wronskian {u a M : ℝ} (ha : 0 < a) (ha' : a ≤ u) (hu : u ≤ R)
    (hj : ∀ t ∈ Icc 0 R, HasDerivAt j (m t) t)
    (hm : ∀ t ∈ Icc 0 R, HasDerivAt m (-K t * j t) t)
    (hj₀ : ∀ t ∈ Icc 0 R, 0 ≤ j t) (hm₀ : ∀ t ∈ Icc 0 R, 0 ≤ m t)
    (hM : 0 ≤ M) (hM' : M * a^2 ≤ 1) (hlast : ∀ t ∈ Icc (u-a) u, -M ≤ K t) :
    a * m u ≤ 2 * j u := by
  have hi : Icc (u-a) u ⊆ Icc 0 R := Icc_subset_Icc (sub_nonneg.mpr ha') hu
  have h := flux_w_upper (sub_le_self u ha.le) hM
    (fun t ht => hj t (hi ht)) (fun t ht => hm t (hi ht))
    (fun t ht => hj₀ t (hi ht)) (fun t ht => hm₀ t (hi ht)) hlast
  rw [sub_sub_cancel] at h
  linarith only [h,mul_le_mul_of_nonneg_right hM' (hj₀ u ⟨ha.le.trans ha',hu⟩)]

/-- On the outer half of the core the logarithmic derivative is at most 2/u. -/
theorem full_turn_core_jacobi (hc : 0 < c) (hc' : c ≤ 1/8) (hq : 0 < Q)
    (hj : ∀ t ∈ Icc 0 R, HasDerivAt j (m t) t)
    (hm : ∀ t ∈ Icc 0 R, HasDerivAt m (-K t * j t) t)
    (hj₀ : ∀ t ∈ Icc 0 R, 0 ≤ j t) (hm₀ : ∀ t ∈ Icc 0 R, 0 ≤ m t)
    (hg : ∀ t ∈ Icc 0 R, |K t| ≤ κ t ^ 2)
    (hκ : ∀ t ∈ Icc 0 (c/Q), Q/2 ≤ κ t ∧ κ t ≤ 2*Q)
    {u : ℝ} (hu : u ∈ Icc (c/Q/2) (c/Q)) (hur : u ≤ R) :
    u * m u ≤ 2 * j u := by
  have hu₀ := (half_pos (div_pos hc hq)).trans_le hu.1
  refine full_turn_wronskian hu₀ le_rfl hur hj hm hj₀ hm₀ (sq_nonneg (2*Q)) ?_ ?_
  · rw [← mul_pow]
    have he : 2*Q*u ≤ 1 := by linarith only [(le_div_iff₀ hq).mp hu.2,hc']
    exact pow_le_one₀ (by positivity) he
  intro t ht
  rw [sub_self] at ht
  obtain ⟨h₁,h₂⟩ := hκ t ⟨ht.1,ht.2.trans hu.2⟩
  have h := (hg t ⟨ht.1,ht.2.trans hur⟩).trans
    (pow_le_pow_left₀ ((half_pos hq).le.trans h₁) h₂ 2)
  exact (abs_le.mp h).1

private theorem full_turn_last {D : ℝ} (hD : 0 < D) (hc : c ≤ 1/8)
    {u : ℝ} (hu : u ≤ R) (hs : c*D/4 ≤ u) (he : d u = D)
    (hd : ∀ t ∈ Icc 0 R, 0 < d t ∧ 0 ≤ κ t ∧ κ t * d t ≤ 1)
    (hlip : ∀ t ∈ Icc 0 R, ∀ v ∈ Icc 0 t, d t ≤ t-v + d v)
    (hg : ∀ t ∈ Icc 0 R, |K t| ≤ κ t ^ 2)
    (hu₀ : 0 ≤ u) : ∀ t ∈ Icc (u-c*D/4) u, -(2/D)^2 ≤ K t := by
  intro t ht
  have ht' : t ∈ Icc 0 R := ⟨(sub_nonneg.mpr hs).trans ht.1,ht.2.trans hu⟩
  have hlo : D/2 ≤ d t := by
    linarith only [ht.1,he,hlip u ⟨hu₀,hu⟩ t ⟨ht'.1,ht.2⟩,hD,
      mul_le_mul_of_nonneg_right hc hD.le]
  obtain ⟨_,hn,hκ⟩ := hd t ht'
  have hu' : κ t ≤ 2/D := (le_div_iff₀ hD).mpr
    (by linarith only [mul_le_mul_of_nonneg_left hlo hn,hκ])
  exact (abs_le.mp ((hg t ht').trans (pow_le_pow_left₀ hn hu' 2))).1

/-- Beyond half the core, use the actual curvature radius at the evaluation point. -/
theorem full_turn_outer_jacobi (hc : 0 < c) (hc' : c ≤ 1/8) (hq : 0 < Q)
    (hj : ∀ t ∈ Icc 0 R, HasDerivAt j (m t) t)
    (hm : ∀ t ∈ Icc 0 R, HasDerivAt m (-K t * j t) t)
    (hj₀ : ∀ t ∈ Icc 0 R, 0 ≤ j t) (hm₀ : ∀ t ∈ Icc 0 R, 0 ≤ m t)
    (hg : ∀ t ∈ Icc 0 R, |K t| ≤ κ t ^ 2)
    (hd : ∀ t ∈ Icc 0 R, 0 < d t ∧ 0 ≤ κ t ∧ κ t * d t ≤ 1)
    (hlip : ∀ t ∈ Icc 0 R, ∀ v ∈ Icc 0 t, d t ≤ t-v + d v)
    (hinit : d 0 ≤ 1/Q) {u : ℝ} (hu : c/Q/2 ≤ u) (hur : u ≤ R) :
    d u * m u ≤ 8/c * j u := by
  have hu₀ := (half_pos (div_pos hc hq)).trans_le hu
  have hd' := (hd u ⟨hu₀.le,hur⟩).1
  have hdu := hlip u ⟨hu₀.le,hur⟩ 0 (left_mem_Icc.mpr hu₀.le)
  have he : c*d u/4 ≤ u := by
    rw [sub_zero] at hdu
    have hu' : c*(1/Q) ≤ 2*u := by rw [← mul_div_assoc,mul_one]; linarith only [hu]
    linarith only [mul_le_mul_of_nonneg_left (hdu.trans (add_le_add le_rfl hinit)) hc.le,
      mul_le_mul_of_nonneg_right hc' hu₀.le,hu',hu₀]
  have hM : (2/d u)^2 * (c*d u/4)^2 ≤ 1 := by
    rw [← mul_pow,show 2/d u*(c*d u/4) = c/2 by field_simp; norm_num]
    exact pow_le_one₀ (by positivity) (by linarith only [hc'])
  have hh := full_turn_wronskian (by positivity) he hur hj hm hj₀ hm₀ (sq_nonneg _) hM
    (full_turn_last hd' hc' hur he rfl hd hlip hg hu₀.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [hh]

end RemovableSingularityLean.StableRemoval
