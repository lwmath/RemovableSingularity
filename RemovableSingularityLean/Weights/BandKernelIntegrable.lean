/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFractionContraction
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Integrability of the differentiated kernel term

§6. The partially admitted mean is bounded by the largest
field norm on the atoms. The entry density for the derivative of
the kernel thus controls the integral in bias and admitted mass.
-/

public section

namespace RemovableSingularityLean.Weights

open Set OrderedLine MeasureTheory

theorem band_kernel_integrable {s : Finset ℝ} {m k : ℝ → ℝ} {L J y : ℝ}
    (hm : ∀ z ∈ s, 0 < m z) (h0 : (0 : ℝ) ∈ s) (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Icc (L-J) (L+J)) (hy : y ∈ s) (hne : y ≠ 0)
    (θ : ℝ) (P : E3 →L[ℝ] E3 →L[ℝ] ℝ) (Y V : ℝ → E3) :
    let f := bandKernelTerm s m k θ P Y V y
    Integrable (Function.uncurry f) (biasMeasure.prod (volume.restrict (Ioc 0 (m y)))) ∧
      ∀ u, IntegrableOn (f u) (Ioc 0 (m y)) := by
  intro f
  have hc := hk.continuous_deriv le_rfl
  have hsup : Function.support (deriv k) ⊆ Icc (L-J) (L+J) :=
    support_deriv_subset.trans (closure_minimal hs isClosed_Icc)
  have hd := integrable_entryDensity hm h0 θ hc hsup hne
  have hf : StronglyMeasurable (Function.uncurry f) :=
    (measurable_entryDensity s m hc θ 0 y).stronglyMeasurable.mul
      ((P (Y y)).continuous.comp_stronglyMeasurable
        ((stronglyMeasurable_entryMean s m V 0 y).add
          (stronglyMeasurable_const (b := θ • Y y))))
  obtain ⟨z,_,hz⟩ := s.exists_max_image (fun b => ‖V b‖) ⟨0,h0⟩
  let C := ‖P (Y y)‖ * (‖V z‖ + ‖θ • Y y‖)
  have hl (u : Bias) (q : ℝ) (hq : q ∈ Ioc 0 (m y)) :
      ‖f u q‖ ≤ ‖entryDensity s m (deriv k) θ 0 y u q‖ * C := by
    unfold f bandKernelTerm
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (((P (Y y)).le_opNorm _).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (norm_entryMean_le hm h0 hz hy hne u hq.1.le) le_rfl)) (norm_nonneg _)
  constructor
  · have hq : ∀ᵐ p ∂biasMeasure.prod (volume.restrict (Ioc 0 (m y))), p.2 ∈ Ioc 0 (m y) :=
      (measurePreserving_snd (μ := biasMeasure)
        (ν := volume.restrict (Ioc 0 (m y)))).quasiMeasurePreserving.ae
          (ae_restrict_mem measurableSet_Ioc)
    exact (hd.1.norm.mul_const C).mono' hf.aestronglyMeasurable
      (hq.mono fun p hp => hl p.1 p.2 hp)
  · intro u
    have hu : StronglyMeasurable (f u) :=
      hf.comp_measurable (g := fun q : ℝ => (u,q)) (measurable_const.prodMk measurable_id)
    exact ((Integrable.norm (hd.2 u)).mul_const C).mono' hu.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono (hl u))

end RemovableSingularityLean.Weights
