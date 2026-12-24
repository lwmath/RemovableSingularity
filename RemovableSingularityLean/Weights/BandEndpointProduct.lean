/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-!
# Differentiating a product with vanishing endpoint displacement

The difference between the continuous factor and its value at the
base point contributes a term of smaller order than the displacement.
-/

public section

namespace RemovableSingularityLean.Weights

open Asymptotics
open scoped Topology

theorem band_endpoint_product {f g : E3 → ℝ} {x : E3} {L : E3 →L[ℝ] ℝ}
    (hf : HasFDerivAt f L x) (hg : ContinuousAt g x) (hz : f x = 0) :
    HasFDerivAt (fun z => f z * g z) (g x • L) x := by
  have hc : (fun z => g z - g x) =o[𝓝 x] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hg.tendsto)
  have he := hc.smul_isBigO hf.isBigO_sub
  simp only [one_smul, smul_eq_mul] at he
  apply HasFDerivAt.of_isLittleO
  refine (he.add (hf.mul_const (g x)).isLittleO).congr_left fun z => ?_
  simp only [hz]
  ring

end RemovableSingularityLean.Weights
