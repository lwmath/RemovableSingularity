/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Energy bound for the test terms over the selected cells

§5. Set the weight to zero where the test vanishes
so that the area formula applies with the prescribed margin. The
resulting bound on the sum controls every individual integral.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry FiniteGenus
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem flux_test_sum {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hsel : FluxTurnSelection S V K H d k P A T) {f : E3 → ℝ}
    (hf : LocallyLipschitzOn S f) (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    {C : ℝ} (hC : 0 ≤ C) (v : E3 → Q → ℝ) :
    let Z := fluxContributing S P V d k
    let I := fun p => fluxParams S P d k p (A p)
    (∀ p ∈ Z, AEMeasurable (v p) (volume.restrict (I p))) →
    (∀ p ∈ Z, ∀ᵐ q ∂volume.restrict (I p), (f (A p q).1 = 0 → v p q = 0) ∧
      E |v p q| ≤ E C * fluxEnergy S f (A p q).1 * E (fluxPolarDensity (A p) q)) →
    (∀ p ∈ Z, IntegrableOn (v p) (I p)) ∧
      E svAreaFactor * (∑' p : Z, ∫⁻ q in I p, E |v p q|) ≤
        E C * ∫⁻ y in S, fluxEnergy S f y ∂μ := by
  intro Z I hm hv
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,harea,_,_,_,_,_,_,htest⟩ := hsel
  obtain ⟨_,_,_,_,_,_,_,_,hfin,_⟩ := htest hf hbuf
  let w := fun x => if f x = 0 then 0 else E C * fluxEnergy S f x
  have hw (x) (hx : x ∈ S) (hne : w x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    hbuf x hx fun h => hne (ite_eq_left h)
  let W := fun p : Z => ∫⁻ q in I p, E |v p q|
  have hc : E C < ⊤ := by
    rw [ENNReal.ofReal_eq_coe_nnreal hC]
    exact ENNReal.coe_lt_top
  have hsum : E svAreaFactor * (∑' p : Z, W p) ≤ E C * ∫⁻ y in S, fluxEnergy S f y ∂μ := by
    calc
      _ ≤ ∫⁻ y in fluxOmega S P d k, w y ∂μ := by
        rw [harea w hw]
        refine mul_le_mul_right (tsum_le_tsum fun p => ?_) _
        apply lintegral_mono_ae
        filter_upwards [hv p p.property] with q h
        by_cases hz : f (A p q).1 = 0
        · simp only [h.1 hz, abs_zero, ENNReal.ofReal_zero, zero_le]
        simpa only [w, ite_eq_right hz] using h.2
      _ ≤ ∫⁻ y in S, w y ∂μ := lintegral_mono_set (fun _ h => h.1)
      _ ≤ _ := by
        rw [← lintegral_const_mul' _ _ hc.ne]
        exact lintegral_mono fun x => by
          unfold w
          split
          · exact zero_le
          exact le_rfl
  refine ⟨?_,hsum⟩
  have hW : (∑' p : Z, W p) < ⊤ := by
    have hu := hsum.trans_lt (ENNReal.mul_lt_top hc hfin)
    by_contra! h
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr svAreaFactor_pos).ne'] at hu
    exact lt_irrefl _ hu
  intro p hp
  refine ⟨(hm p hp).aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs]
  exact (le_tsum W ⟨p,hp⟩).trans_lt hW

end RemovableSingularityLean.IntrinsicFlux
