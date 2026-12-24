/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Disjoint center balls and the intrinsic radius on doubled cores

§5. Separation excludes a competing center even on
the closed ball of twice the offset. The positive offset then bounds
the reciprocal of the envelope by the local curvature scale.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S P : Set E3} {d k : ℝ} {p x : E3}

theorem flux_ball_disjoint (hs : embedded_surface S) (hPS : P ⊆ S) (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q) :
    P.PairwiseDisjoint (fun p => {x ∈ S | D S p x < E (k * R S d p)}) := by
  intro p hp q hq hne
  refine disjoint_left.mpr fun x hx hy => ?_
  have h := (intrinsicEDist_triangle S p x q).trans_lt
    (ENNReal.add_lt_add hx.2 ((intrinsicEDist_comm S x q).trans_lt hy.2))
  rw [← ENNReal.ofReal_add (mul_pos hk (cappedRadius_pos hs hd (hPS hp))).le
    (mul_pos hk (cappedRadius_pos hs hd (hPS hq))).le] at h
  exact h.not_ge (hsep p hp q hq hne)

theorem flux_core_unique (hs : embedded_surface S) (hPS : P ⊆ S) (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hp : p ∈ P) (hx : D S p x ≤ E (2 * (k * R S d p / 20))) :
    fluxEnvelope S P d k x = fluxCost S d k p x ∧
      ∀ q ∈ P, q ≠ p → fluxCost S d k p x < fluxCost S d k q x := by
  have hlt (q) (hq : q ∈ P) (hne : q ≠ p) : fluxCost S d k p x < fluxCost S d k q x := by
    have hr := mul_pos hk (cappedRadius_pos hs hd (hPS hp))
    have ht := mul_pos hk (cappedRadius_pos hs hd (hPS hq))
    by_contra! h
    have hq' : D S x q ≤ fluxCost S d k p x :=
      (intrinsicEDist_comm S x q).trans_le ((le_add_self).trans h)
    have hbad := (hsep p hp q hq hne.symm).trans ((intrinsicEDist_triangle S p x q).trans
      (add_le_add hx (hq'.trans (add_le_add_right hx _))))
    have hl : 0 < k * R S d p / 20 := by positivity
    have hu := mul_pos zero_lt_two hl
    rw [← ENNReal.ofReal_add hl.le hu.le, ← ENNReal.ofReal_add hu.le (add_pos hl hu).le] at hbad
    exact hbad.not_gt ((ENNReal.ofReal_lt_ofReal_iff (add_pos hr ht)).mpr
      (by linarith only [hr, ht]))
  refine ⟨le_antisymm (iInf₂_le p hp) (le_iInf₂ ?_), hlt⟩
  intro q hq
  rcases eq_or_ne q p with rfl | hne
  · exact le_rfl
  exact (hlt q hq hne).le

theorem flux_core_inverse {c : ℝ} (hs : embedded_surface S) (hPS : P ⊆ S)
    (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hp : p ∈ P) (hx : D S p x ≤ E (2 * (k * R S d p / 20))) (hc : 0 < c)
    (hcurv : c / 2 ≤ R S d p * (1 + gapBaseCurvature S x)) :
    (fluxEnvelope S P d k x).toReal⁻¹ ≤ 40 / (k * c) * (1 + gapBaseCurvature S x) := by
  have hr := mul_pos hk (cappedRadius_pos hs hd (hPS hp))
  have hl : 0 < k * R S d p / 20 := by positivity
  rw [(flux_core_unique hs hPS hd hk hsep hp hx).1, fluxCost,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (hx.trans_lt ENNReal.ofReal_lt_top).ne,
    ENNReal.toReal_ofReal hl.le, ← one_div]
  refine (one_div_le_one_div_of_le hl (le_add_of_nonneg_right ENNReal.toReal_nonneg)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hl (mul_pos hk hc), one_mul]
  linarith only [mul_le_mul_of_nonneg_left hcurv hk.le]

end RemovableSingularityLean.IntrinsicFlux
