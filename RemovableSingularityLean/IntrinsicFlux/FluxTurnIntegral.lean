/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCellDiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Intrinsic defect integral on the minimizing segment

§5. On the open segment the polar defect is the actual
divergence defect. The terminal point has zero interval measure, so
the change of integrand does not choose a value at a tie.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open MeasureTheory
open scoped RealInnerProductSpace

/-- Used only where the trace exists. -/
@[expose] noncomputable def fluxDiv (S : Set E3) (e : E3 → E3) (x : E3) : ℝ :=
  Classical.epsilon (fluxHasDiv S e x)

theorem fluxHasDiv.eq {S : Set E3} {e : E3 → E3} {x : E3} {a : ℝ}
    (h : fluxHasDiv S e x a) : fluxDiv S e x = a := by
  have hh : fluxHasDiv S e x (fluxDiv S e x) := Classical.epsilon_spec ⟨a,h⟩
  obtain ⟨_,⟨Y,hY,he⟩,⟨b,hb,ht⟩,hs⟩ := h
  exact (hh.2.2.2 Y hY he b hb ht).symm.trans (hs Y hY he b hb ht)

/-- Signed error in the radial divergence. -/
@[expose] noncomputable def fluxError (S : Set E3) (s : E3 → ℝ) (x : E3) : ℝ :=
  fluxDiv S (fluxDirection S s) x - 1 / s x

theorem flux_turn_integral {S : Set E3} {s : E3 → ℝ} {γ : ℝ → E3}
    {l T : ℝ} {j m : ℝ → ℝ} (hl : 0 < l) (ht : l ≤ T)
    (hs : ∀ t ∈ Ioo 0 T, s (γ t) = l + t)
    (hd : ∀ t ∈ Ioo 0 T, fluxHasDiv S (fluxDirection S s) (γ t) (m t / j t))
    (f : ℝ → ℝ) :
    let u := fluxError S s
    let v := fluxDefect j m l
    (∫ t in l..T, j t * (f t ^ 2 * (|u (γ t)| / s (γ t) + u (γ t) ^ 2))) =
      ∫ t in l..T, j t * (f t ^ 2 * (|v t| / (l+t) + v t ^ 2)) := by
  intro u v
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le ht]
  intro t h
  have hi : t ∈ Ioo 0 T := ⟨hl.trans h.1,h.2⟩
  simp only [u,v,fluxError,fluxDefect,(hd t hi).eq,hs t hi]

end RemovableSingularityLean.IntrinsicFlux
