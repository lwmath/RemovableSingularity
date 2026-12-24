/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxQuarter
import RemovableSingularityLean.IntrinsicFlux.FluxCorrected
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Jacobi factor on the terminal part of a minimizing ray

§5. The logarithmic derivative bound at
each intermediate radius controls the loss in the angular factor
when moving back from the terminal point by at most (l + T) / 16.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature

theorem flux_terminal_jacobi {T H l d b : ℝ} {j m : ℝ → ℝ} {S : Set E3} {γ V : ℝ → E3}
    (hs : embedded_surface S) (hγ : ∀ t ∈ Icc 0 T, MassUnitAt S γ V t)
    (hl : 0 < l) (hlt : 2*l ≤ T)
    (hcomp : ∀ t ∈ Icc l T, l + t ≤ 5 / 4 * cappedRadius S d (γ t))
    (K : ℝ → ℝ) (he : ∀ t, K t = massGauss S (γ t))
    (ht : T < 2*d) (hH : 0 ≤ H) (hsmall : H * (2*d)^2 ≤ 1 / 8)
    (hj : j 0 = 0) (hm : m 0 = 1) (hK : ∀ t ∈ Ico 0 (2*d), K t ≤ H)
    (hj' : ∀ t ∈ Ico 0 (2*d), HasDerivAt j (m t) t)
    (hm' : ∀ t ∈ Ico 0 (2*d), HasDerivAt m (-K t * j t) t)
    (hb : b ∈ Ioc 0 (1/16)) :
    0 ≤ j T ∧ ∀ t ∈ Icc (T - b*(l+T)) T, j T ≤ 2 * j t := by
  have hd : 0 < d := by linarith only [hl,hlt,ht]
  have hT : T ∈ Icc l T := right_mem_Icc.mpr (by linarith only [hl,hlt])
  have hbound (t) (h : t ∈ Icc l T) :
      0 < j t ∧ 0 < m t ∧ m t * (l+t) ≤ 6 * j t := by
    have ht₀ := hl.trans_le h.1
    have hi : Icc 0 t ⊆ Ico 0 (2*d) :=
      fun _ hu => ⟨hu.1,hu.2.trans_lt (h.2.trans_lt ht)⟩
    have hlast : ∀ r ∈ Icc (t - (l+t)/4) t, -(8 / (l+t)^2) ≤ K r := by
      intro r hr
      rw [he]
      exact flux_last_quarter hs hd (by linarith only [hl,h.1]) (add_pos hl ht₀)
        (hcomp t h) (fun u hu => hγ u ⟨hu.1,hu.2.trans h.2⟩) r hr
    obtain ⟨hp,hpos,hup,_⟩ := flux_corrected_bounds hj hm (fun u hu => hj' u (hi hu))
      (fun u hu => hm' u (hi hu)) hH (fun u hu => hK u (hi hu))
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le (h.2.trans ht.le) 2) hH).trans hsmall)
      hl (by linarith only [hl,h.1]) hlast
    exact ⟨hp,by simpa only [zero_mul] using (lt_div_iff₀ hp).mp hpos,
      (div_le_div_iff₀ hp (add_pos hl ht₀)).mp hup⟩
  have hdj (t) (h : t ∈ Icc l T) := hj' t ⟨hl.le.trans h.1,h.2.trans_lt ht⟩
  have hc : ContinuousOn j (Icc l T) := fun t h => (hdj t h).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn j (Icc l T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc l T) hc ?_
    intro r hr
    have hr' := interior_subset hr
    rw [(hdj r hr').deriv]
    exact (hbound r hr').2.1
  have hjT := (hbound T hT).1.le
  refine ⟨hjT,?_⟩
  intro t h
  rcases h.2.eq_or_lt with heq | htT
  · rw [heq]
    exact le_mul_of_one_le_left hjT one_le_two
  have hlen := mul_le_mul_of_nonneg_right hb.2 (add_pos hl (hl.trans_le hT.1)).le
  have hlt' : l ≤ t := by linarith only [hlen,h.1,hlt,hl]
  have hsub : Icc t T ⊆ Icc l T := Icc_subset_Icc_left hlt'
  obtain ⟨r,hr,heq⟩ := exists_hasDerivAt_eq_slope j m htT (hc.mono hsub)
    (fun u hu => hdj u (hsub (Ioo_subset_Icc_self hu)))
  have hr' := hsub (Ioo_subset_Icc_self hr)
  obtain ⟨_,hpos,hup⟩ := hbound r hr'
  have hstep : 12 * (T-t) ≤ l+r := by linarith only [hlen,h.1,hr.1,hlt,hl]
  have hdiff := (eq_div_iff (sub_pos.mpr htT).ne').mp heq
  linarith only [mul_le_mul_of_nonneg_left hstep hpos.le,hup,hmono hr' hT hr.2,hdiff]

end RemovableSingularityLean.IntrinsicFlux
