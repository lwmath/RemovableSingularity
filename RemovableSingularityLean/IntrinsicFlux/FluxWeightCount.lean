/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# A uniform count for separated centers

Rescale the enclosing ball to radius 192. Each open ball of radius
one quarter contains at most one rescaled center, so the size of a
single finite cover bounds all the counts.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric

theorem flux_weight_count :
    ∃ N : ℕ, ∀ (P : Finset E3) (z : E3) (r : ℝ), 0 < r →
      (∀ p ∈ P, dist p z ≤ 192 * r) →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → r / 2 ≤ dist p q) → P.card ≤ N := by
  obtain ⟨C,_,hC⟩ := (isCompact_closedBall (0 : E3) 192).elim_nhds_subcover
    (fun p => ball p (1/4)) (fun p _ => ball_mem_nhds p (by norm_num))
  refine ⟨C.card,?_⟩
  intro P z r hr hb hs
  let f := fun p : E3 => r⁻¹ • (p-z)
  have hc (p : P) : ∃ c : C, dist (f p) c < 1/4 := by
    have hm : f p ∈ closedBall (0 : E3) 192 := by
      unfold f
      rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_le_iff₀ hr, ← dist_eq_norm, mul_comm r]
      exact hb p p.property
    obtain ⟨c,hc,hmem⟩ := mem_iUnion₂.mp (hC hm)
    exact ⟨⟨c,hc⟩,hmem⟩
  choose g hg using hc
  have hi : Function.Injective g := by
    intro p q he
    apply Subtype.ext
    by_contra hpq
    have hp := hg p
    rw [he] at hp
    have hd : dist (f p) (f q) < 1/2 := by
      linarith only [dist_triangle_right (f p) (f q) (g q : E3),hp,hg q]
    unfold f at hd
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm, inv_mul_lt_iff₀ hr] at hd
    linarith only [hd,hs p p.property q q.property hpq]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hi

end RemovableSingularityLean.IntrinsicFlux
