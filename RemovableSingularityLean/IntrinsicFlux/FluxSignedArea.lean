/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm

/-!
# The signed area formula on the exterior

§5. The angular density is nonnegative,
so the same area formula applies to the absolute value and to both
parts of the signed integrand. The finite family of integrable
pullbacks gives absolute integrability on the surface.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory LocalGeometry
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem flux_signed_area {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hsel : FluxTurnSelection S V K H d k P A T)
    {w : E3 → ℝ} (hbuf : ∀ x ∈ S, w x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (hw : AEMeasurable w ((μ).restrict (fluxOmega S P d k))) :
    let Z := fluxContributing S P V d k
    let I := fun p => fluxParams S P d k p (A p)
    ∀ v : Z → Q → ℝ, (∀ p : Z, IntegrableOn (v p) (I p)) →
    (∀ p : Z, ∀ᵐ q ∂volume.restrict (I p), w (A p q).1 * fluxPolarDensity (A p) q = v p q) →
    IntegrableOn w (fluxOmega S P d k) (μ) ∧
    (∫ y in fluxOmega S P d k, w y ∂μ) = svAreaFactor * ∑' p : Z, ∫ q in I p, v p q := by
  intro Z I v hi he
  obtain ⟨hP,_,_,_,_,_,_,_,_,_,_,harea,_⟩ := hsel
  have hZ : Z.Finite := hP.subset fun _ h => h.1
  let _ : Fintype Z := hZ.fintype
  have h (g : ℝ → ℝ≥0∞) (hg : g 0 = 0)
      (hm : ∀ x j : ℝ, 0 ≤ j → g (x*j) = g x * E j) :
      (∫⁻ y in fluxOmega S P d k, g (w y) ∂μ) =
        E svAreaFactor * ∑ p : Z, ∫⁻ q in I p, g (v p q) := by
    have hb (x) (hx : x ∈ S) (hx' : g (w x) ≠ 0) : closedBall x (13/4*d) ⊆ V :=
      hbuf x hx fun hz => hx' ((congrArg g hz).trans hg)
    rw [harea (fun x => g (w x)) hb,tsum_fintype]
    congr 1
    refine Finset.sum_congr rfl fun p _ => lintegral_congr_ae ?_
    filter_upwards [he p] with q hq
    rw [← hq,hm _ (fluxPolarDensity (A p) q) (norm_nonneg _)]
  have hw' : IntegrableOn w (fluxOmega S P d k) (μ) := by
    refine ⟨hw.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [h (fun x => ‖x‖ₑ) (by simp) (fun x j hj => by
      rw [Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_nonneg hj,ENNReal.ofReal_mul (abs_nonneg _),
        Real.eNorm_eq_ofReal_abs])]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.mpr fun p _ => (hi p).hasFiniteIntegral)
  have hp (p : Z) : (∫⁻ q in I p, E (v p q)) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm (v p)).trans_lt (hi p).hasFiniteIntegral).ne
  have hn (p : Z) : (∫⁻ q in I p, E (-v p q)) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm (-v p)).trans_lt (hi p).neg.hasFiniteIntegral).ne
  refine ⟨hw',?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hw',
    h E ENNReal.ofReal_zero (fun _ _ hj => ENNReal.ofReal_mul' hj),
    h (fun x => E (-x)) (by simp) (fun x j hj => by rw [← neg_mul,ENNReal.ofReal_mul' hj]),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal svAreaFactor_pos.le,
    ← mul_sub,ENNReal.toReal_sum (fun p _ => hp p),ENNReal.toReal_sum (fun p _ => hn p),
    ← Finset.sum_sub_distrib,tsum_fintype]
  congr 1
  exact Finset.sum_congr rfl fun p _ =>
    (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi p)).symm

end RemovableSingularityLean.IntrinsicFlux
