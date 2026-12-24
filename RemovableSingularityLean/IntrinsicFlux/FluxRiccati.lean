/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Riccati identities along a minimizing ray

§5. Subtract the reciprocal shifted radius from the
logarithmic derivative of the Jacobi factor. Adding a multiple of
the shifted radius produces a bounded error, including the term
from differentiating the Jacobi factor.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

/-- Deviation of the ray divergence from the reciprocal shifted radius. -/
@[expose] noncomputable def fluxDefect (j m : ℝ → ℝ) (l t : ℝ) : ℝ :=
  m t / j t - 1 / (l + t)

theorem flux_riccati {j m K : ℝ → ℝ} {l t : ℝ} (ht : 0 < l + t)
    (hj : HasDerivAt j (m t) t) (hm : HasDerivAt m (-K t * j t) t) (hpos : 0 < j t) :
    HasDerivAt (fun r => m r / j r) (-K t - (m t / j t) ^ 2) t ∧
    HasDerivAt (fun r => j r * fluxDefect j m l r)
      (j t * (-K t - fluxDefect j m l t / (l + t))) t ∧
    ∀ κ : ℝ, let U := fun r => fluxDefect j m l r + κ * (l + r)
      HasDerivAt (fun r => j r * U r)
        (j t * (-K t - U t / (l + t) + κ * (2 + (l + t) * (m t / j t)))) t := by
  have hq : HasDerivAt (fun r => m r / j r) (-K t - (m t / j t) ^ 2) t := by
    convert hm.fun_div hj hpos.ne' using 1
    field_simp
  have hs : HasDerivAt (fun r => l + r) 1 t := (hasDerivAt_id' t).const_add l
  have hd : HasDerivAt (fluxDefect j m l)
      (-K t - (m t / j t) ^ 2 - (0 * (l + t) - 1 * 1) / (l + t) ^ 2) t :=
    hq.sub ((hasDerivAt_const t (1 : ℝ)).fun_div hs ht.ne')
  refine ⟨hq,?_,?_⟩
  · convert hj.mul hd using 1
    unfold fluxDefect
    field_simp
    ring
  intro κ U
  convert hj.mul (hd.add (hs.const_mul κ)) using 1
  simp only [U,Pi.add_apply,fluxDefect]
  field_simp
  ring

theorem flux_riccati_error {j m : ℝ → ℝ} {l t C : ℝ} (ht : 0 < l + t)
    (h : |m t / j t| ≤ C / (l + t)) (κ : ℝ) :
    |κ * (2 + (l + t) * (m t / j t))| ≤ |κ| * (2 + C) := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg κ)
  rw [abs_mul,abs_of_pos ht,abs_of_pos two_pos]
  exact add_le_add_right ((le_div_iff₀' ht).mp h) _

end RemovableSingularityLean.IntrinsicFlux
