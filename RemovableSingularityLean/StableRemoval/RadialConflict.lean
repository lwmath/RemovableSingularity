/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialWeighted
public import RemovableSingularityLean.StableRemoval.RadialPairing
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two tests of one weighted pairing

§7. The approximating forms may depend
on the angular tolerance. Fix that tolerance before choosing the
term of the sequence. Keep the signed radial integral on the left.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open LocalGeometry Weights MeasureTheory Filter Asymptotics
open scoped RealInnerProductSpace Topology

theorem radial_pairing_conflict {S : Set E3} {F : E3 → E3 → ℝ}
    {n : E3 → E3} {e : E3 → Fin 2 → E3} {a : E3 → ℝ}
    {f : ℕ → E3 → ℝ} {Γ X : ℕ → E3 → E3} {θ d : ℕ → ℝ} {l b α C : ℝ}
    (hS : MeasurableSet S) (hl : 0 < l)
    (hg : ∀ x ∈ S, ContDiffAt ℝ 3 (Function.uncurry F) (x,n x))
    (hell : ∀ x ∈ S, ∀ w, ⟪n x,w⟫ = 0 → l * ‖w‖ ^ 2 ≤ joP F (x,n x) w w)
    (hn : ∀ x ∈ S, ‖n x‖ = 1) (he : ∀ x ∈ S, Orthonormal ℝ (e x))
    (ht : ∀ x ∈ S, ∀ i, ⟪n x,e x i⟫ = 0)
    (ha : ∀ x ∈ S, 0 ≤ a x)
    (hα : 0 ≤ α) (hα' : α < 1) (hb : 0 < b) (hd : d =o[atTop] θ)
    (hfield : ∀ᶠ q in atTop, 0 < θ q ∧
      (∀ x ∈ S, ⟪n x,Γ q x⟫ = 0) ∧ (∀ x ∈ S, ⟪n x,X q x⟫ = 0) ∧
      ∃ (hΓ : MemLp (radialWeighted F n e (f q) (Γ q)) 2 (radialMeasure.restrict S))
        (hX : MemLp (radialWeighted F n e (f q) (X q)) 2 (radialMeasure.restrict S)),
        b ≤ ‖hX.toLp _‖ ∧
        ‖hΓ.toLp _ - θ q • hX.toLp _‖ ≤ α * ‖hΓ.toLp _‖ + d q)
    (hupper : ∀ᶠ σ in 𝓝[>] (0:ℝ), ∃ r : ℕ → ℝ, r =o[atTop] θ ∧
      ∀ᶠ q in atTop,
        IntegrableOn (fun x => f q x ^ 2 * a x * (⟪x,n x⟫ / ‖x‖) ^ 2) S radialMeasure ∧
        (∫ x in S, f q x ^ 2 * joP F (x,n x) (Γ q x) (X q x) ∂radialMeasure) +
          2 * (∫ x in S, f q x ^ 2 * a x * (⟪x,n x⟫ / ‖x‖) ^ 2 ∂radialMeasure)
          ≤ C * σ * θ q + r q) : False := by
  let c := b^2/12
  have hc : 0 < c := by unfold c; positivity
  have hlim : Tendsto (fun σ : ℝ => C * σ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))).const_mul C
  obtain ⟨σ,⟨r,hr,hup⟩,hσ⟩ := (hupper.and (hlim.eventually (gt_mem_nhds hc))).exists
  have hε : 0 < (1-α) * b^2/2 := by have := sub_pos.mpr hα'; positivity
  obtain ⟨q,⟨hθ,hu,hv,hΓ,hX,hx,hcon⟩,⟨_,hU⟩,hr',hd'⟩ :=
    (hfield.and (hup.and ((hr.def hc).and (hd.def (Real.sqrt_pos.mpr hε))))).exists
  rw [Real.norm_of_nonneg hθ.le,Real.norm_eq_abs] at hr' hd'
  have herr := pow_le_pow_left₀ (abs_nonneg _) hd' 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hε.le] at herr
  have hh := radial_pairing_lower hα hα' hθ hb hx hcon (by linarith only [herr])
  rw [radial_weighted_inner hS hl hg hell hn he ht hu hv hΓ hX] at hh
  have hm : 0 ≤ ∫ x in S, f q x ^ 2 * a x * (⟪x,n x⟫ / ‖x‖) ^ 2 ∂radialMeasure :=
    setIntegral_nonneg hS fun x hx =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (ha x hx)) (sq_nonneg _)
  have hσ' := mul_lt_mul_of_pos_right (show C*σ < c from hσ) hθ
  have hp := mul_pos hc hθ
  unfold c at hσ' hp hr'
  linarith only [hh,hU,hm,hσ',hp,(abs_le.mp hr').2]

end RemovableSingularityLean.StableRemoval
