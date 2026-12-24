/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.OrderedLine.OperatorBounds

/-!
# Integrability of one edge contribution

§6. For a fixed entering atom, only the value of the first
field at that atom enters the integrand. Normalize this value and
restore the constant factor after applying the unit bound.
-/

public section

namespace RemovableSingularityLean.Weights

open Set OrderedLine MeasureTheory

theorem band_edge_integrable {s : Finset ℝ} {m k : ℝ → ℝ} {L J y : ℝ}
    (hm : ∀ z ∈ s, 0 < m z) (h0 : (0 : ℝ) ∈ s) (hk : Continuous k)
    (hs : Function.support k ⊆ Icc (L-J) (L+J)) (hp : ∀ v, 0 ≤ k v)
    (hy : y ∈ s) (hne : y ≠ 0) (θ : ℝ) (Q V : ℝ → E3) :
    let f := edgeIntegrand s m k θ (fun _ _ b => Q b) V 0 y
    Integrable (Function.uncurry f) (biasMeasure.prod (volume.restrict (Ioc 0 (m y)))) ∧
      ∀ u, IntegrableOn (f u) (Ioc 0 (m y)) := by
  intro f
  let C := ‖Q y‖ + 1
  let U := fun (_ : Bias) (_ b : ℝ) => C⁻¹ • Q b
  have hc : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hu (u : Bias) : ‖U u 0 y‖ ≤ 1 := by
    unfold U
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc, mul_one]
    exact le_add_of_nonneg_right zero_le_one
  have hi := integrable_edgeIntegrand (Y := U) hm h0 θ hk hs hp V hy hne
    stronglyMeasurable_const hu
  have hf : f = fun u q => C * edgeIntegrand s m k θ U V 0 y u q := by
    funext u q
    unfold f edgeIntegrand U
    rw [real_inner_smul_left, mul_left_comm C, mul_inv_cancel_left₀ hc.ne']
  rw [hf]
  exact ⟨hi.1.const_mul C, fun u => Integrable.const_mul (hi.2 u) C⟩

end RemovableSingularityLean.Weights
