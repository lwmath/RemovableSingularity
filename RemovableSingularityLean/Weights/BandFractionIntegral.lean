/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFractionContraction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrating the contracted derivative over the fraction of an atom

§6. The derivative uses the moving order at
each point. After differentiation, the substitution from fraction to
mass cancels the factor of the entering weight.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set OrderedLine MeasureTheory

private theorem band_fraction_substitution {a : ℝ} (ha : 0 < a) {f h : ℝ → ℝ}
    (hi : IntegrableOn f (Ioc 0 a))
    (he : EqOn h (fun r => a * f (r * a)) (Ioc 0 1)) :
    IntegrableOn h (Ioc 0 1) ∧ (∫ r in Ioc 0 1, h r) = ∫ q in Ioc 0 a, f q := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr hi
  have hcomp : IntegrableOn (fun r => f (r * a)) (Ioc 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    simpa only [zero_div, div_self ha.ne'] using hint.comp_mul_right (c := a)
  refine ⟨IntegrableOn.congr_fun (hcomp.const_mul a) he.symm measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he, integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul,
    intervalIntegral.integral_of_le ha.le]

theorem band_fraction_integral {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
    {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ} {s : Finset ℝ} {k : ℝ → ℝ}
    {y : ℝ} {u : Bias} (hS : embedded_surface S) (hx : 0 < ‖x‖)
    (hf : bandFrame S M δ i x p n s a) (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hy : y ∈ s) (hne : y ≠ 0) (hu : Set.InjOn (fun b => entryTime 0 b u) s)
    (θ : ℝ) (hk : ContDiff ℝ 1 k) (P : E3 →L[ℝ] E3 →L[ℝ] ℝ) :
    let w := fun b z => bandMass W (p z) (n z) (a b z)
    let m := fun b => w b x
    let t := fun z => entryTime 0 (a y z) u
    let σ := fun (r : ℝ) z => (∑ b ∈ s with entryTime 0 (a b z) u < t z, w b z) + r * w y z
    let U := fun r z => -log (σ r z * t z ^ θ)
    let V := fun b => bandRaise x (bandHitForm S W (bandHit p n a b) x) - θ • bandR S x
    let Y := fun b => bandRaise x (bandHeightForm p a x b)
    let Q := fun (_ : Bias) (_ b : ℝ) => (InnerProductSpace.toDual ℝ E3).symm (P (Y b))
    let g := fun r z => k (U r z) * (w y z / σ r z)
    IntegrableOn (bandKernelTerm s m k θ P Y V y u) (Ioc 0 (m y)) →
    IntegrableOn (edgeIntegrand s m k θ Q V 0 y u) (Ioc 0 (m y)) →
    IntegrableOn (fun r => -P (Y y) (bandRaise x (fderiv ℝ (g r) x))) (Ioc (0:ℝ) 1) ∧
      (∫ r in Ioc (0:ℝ) 1, -P (Y y) (bandRaise x (fderiv ℝ (g r) x))) =
        (∫ q in Ioc 0 (m y), bandKernelTerm s m k θ P Y V y u q) -
          ∫ q in Ioc 0 (m y), edgeIntegrand s m k θ Q V 0 y u q := by
  intro w m t σ U V Y Q g hki hei
  have hm : 0 < m y := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hc, _⟩ := hf
    exact hw _ (hc y hy).2.2.2
  rw [← integral_sub hki hei]
  refine band_fraction_substitution hm (hki.sub hei) ?_
  intro r hr
  exact (band_fraction_contraction hS hx hf hw hreg hy hne hu hr.1.le θ hk P).2

end RemovableSingularityLean.Weights
