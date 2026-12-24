/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCorrected
import RemovableSingularityLean.IntrinsicFlux.FluxYoung
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Pointwise absorption in the differentiated ray flux

§5. Absorb the mixed derivative term before integration.
The same nonnegative density controls both the absolute first moment
and the square of the divergence defect.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

theorem flux_pointwise {T H l : ℝ} {K j m f : ℝ → ℝ}
    (hj : j 0 = 0) (hm : m 0 = 1)
    (hj' : ∀ t ∈ Icc 0 T, HasDerivAt j (m t) t)
    (hm' : ∀ t ∈ Icc 0 T, HasDerivAt m (-K t * j t) t)
    (hH : 0 ≤ H) (hK : ∀ t ∈ Icc 0 T, K t ≤ H) (hsmall : H * T^2 ≤ 1 / 8)
    (hl : 0 < l) (ht : l ≤ T)
    (hlast : ∀ t ∈ Icc (T - (l+T)/4) T, -(8 / (l+T)^2) ≤ K t)
    (hf : DifferentiableAt ℝ f T) :
    let U := fluxCorrected j m l H
    let u := fluxDefect j m l
    j T * (f T ^ 2 * (|u T| / (l+T) + u T ^ 2)) +
      16 * deriv (fun t => f t ^ 2 * (j t * U t)) T ≤
      j T * (256 * (deriv f T)^2 + (16 * |K T| + 136 * H) * (f T)^2) := by
  intro U u
  obtain ⟨hp,_,_,hu,hp',hh,hE,hD⟩ :=
    flux_corrected_bounds hj hm hj' hm' hH hK hsmall hl (by linarith only [hl,ht]) hlast
  have hs := add_pos hl (hl.trans_le ht)
  have he : U T = u T + H*(l+T) := rfl
  have h := flux_young (K := K T) hs hH hu he hp' hh hE (f T) (deriv f T)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hp.le)
  have hder := (hf.hasDerivAt.fun_pow 2).mul hD
  erw [hder.deriv]
  unfold U u
  exact le_of_eq (by ring)

end RemovableSingularityLean.IntrinsicFlux
