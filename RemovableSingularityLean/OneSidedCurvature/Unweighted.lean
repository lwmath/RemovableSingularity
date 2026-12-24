/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassDistribution
public import RemovableSingularityLean.OneSidedCurvature.MassPolar
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unweighted curvature-radius estimate

§4. Use the higher integrability inequality on a cutoff
equal to one on the intermediate region. On that region the curvature
integral controls the right side of the mass estimate with constant test.
The two inequalities are still explicit antecedents.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal

theorem unweighted_of_mass_and_higher {η₀ η₁ a A B L : ℝ}
    (hη : 0 < η₀) (hη' : η₀ < η₁) (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S U V W : Set E3} {μ : Measure E3} {d : ℝ} {u : E3 → ℝ},
      let q := 2 + η₁
      let κ := gapBaseCurvature S
      embedded_surface S → 0 < d → S ∩ V ⊆ S ∩ W → S ∩ W ⊆ S ∩ U →
      MeasurableSet (S ∩ W) →
      (∀ x ∈ S ∩ W, u x = 1) →
      (∀ x ∈ S ∩ U, 0 ≤ u x ∧ u x ≤ 1 ∧ ‖gapBaseGradient S u x‖ ≤ L) →
      (∫⁻ x in S ∩ U, ENNReal.ofReal ((1 + κ x) ^ q * u x ^ q) ∂μ) ≤
        ENNReal.ofReal B * (∫⁻ x in S ∩ U,
          ENNReal.ofReal (‖gapBaseGradient S u x‖ ^ q + u x ^ q) ∂μ) →
      (∀ t ∈ Ioc 0 a, (∫⁻ _ in {x ∈ S ∩ V | cappedRadius S d x < t},
        ENNReal.ofReal (|(1 : ℝ)| ^ q) ∂μ) ≤
          ENNReal.ofReal (A * t ^ q) * ∫⁻ x in S ∩ W, massEnergy S q (fun _ => 1) x ∂μ) →
      (∫⁻ x in S ∩ V, ENNReal.ofReal (cappedRadius S d x ^ (-(2 + η₀))) ∂μ) ≤
        ENNReal.ofReal C * μ (S ∩ U) := by
  let q := 2 + η₁
  have hq : 0 < q := by unfold q; linarith
  let K := B * (L ^ q + 1)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨C,hC,hbound⟩ := mass_distribution (by positivity : 0 < 2 + η₀)
    (show 2 + η₀ < q by unfold q; linarith) ha (mul_nonneg hA hK)
  refine ⟨C,hC,?_⟩
  intro S U V W μ d u _ κ hs hd hVW hWU hm hone hu hhi hmass
  have hcut : (∫⁻ x in S ∩ U, ENNReal.ofReal (‖gapBaseGradient S u x‖ ^ q + u x ^ q) ∂μ) ≤
      ENNReal.ofReal (L ^ q + 1) * μ (S ∩ U) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨h₀,h₁,hg⟩ := hu x hx
    exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) hg hq.le)
      (Real.rpow_le_one h₀ h₁ hq.le)
  have henergy : (∫⁻ x in S ∩ W, massEnergy S q (fun _ => 1) x ∂μ) ≤
      ENNReal.ofReal K * μ (S ∩ U) := by
    unfold K
    rw [ENNReal.ofReal_mul hB,mul_assoc]
    refine le_trans ?_ (hhi.trans (mul_le_mul_right hcut _))
    refine le_trans ?_ (lintegral_mono_set hWU)
    apply setLIntegral_mono' hm
    intro x hx
    have hg : gapBaseGradient S (fun _ => 1) x = 0 := by
      simp [gapBaseGradient,gapTangentialGradient,gradientWithin]
    simp only [massEnergy,hg,norm_zero,Real.zero_rpow hq.ne',abs_one,Real.one_rpow,
      mul_one,add_zero,hone x hx]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (gapBaseCurvature_nonneg S x)
      (le_add_of_nonneg_left zero_le_one) hq.le)
  refine hbound hs hd inter_subset_left (measure_mono (hVW.trans hWU)) ?_
  intro t ht
  have h := hmass t ht
  rw [setLIntegral_const,abs_one,Real.one_rpow,ENNReal.ofReal_one,one_mul] at h
  refine (h.trans (mul_le_mul_right henergy _)).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg hA (Real.rpow_nonneg ht.1.le q)),
    mul_right_comm A]

end RemovableSingularityLean.OneSidedCurvature
