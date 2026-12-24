/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassGradient
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Measurable pullbacks on the minimizing polar domain

§4. Restrict continuous polar data to the measurable
nearest-center cell. The test only has to be relatively C¹ there.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal ContDiff

theorem mass_polar_measurable {S M : Set E3} {s : ℝ} {w : E3 → ℝ}
    {P : ℝ × ℝ → E3} {J : Set (ℝ × ℝ)} {j : ℝ × ℝ → ℝ}
    (hs : embedded_surface S) (hm : M ⊆ S) (hM : MeasurableSet M)
    (hw : ∀ y ∈ M, ContDiffWithinAt ℝ 1 w S y) (hexp : 0 ≤ s)
    (hJ : MeasurableSet J) (hp : ContinuousOn P J) (hj : ContinuousOn j J) :
    let D := J ∩ P ⁻¹' M
    MeasurableSet D ∧
    AEMeasurable (fun q => ENNReal.ofReal (|w (P q)| ^ s) * ENNReal.ofReal (j q))
      (volume.restrict D) ∧
    AEMeasurable (fun q => massEnergy S s w (P q) * ENNReal.ofReal (j q))
      (volume.restrict D) := by
  intro D
  have hd : MeasurableSet D := by
    have he : D = ((↑) : J → ℝ × ℝ) '' ((J.domRestrict P) ⁻¹' M) := by
      ext q
      exact ⟨fun h => ⟨⟨q,h.1⟩,h.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩
    rw [he]
    exact hJ.subtype_image ((continuousOn_iff_continuous_domRestrict.mp hp).measurable hM)
  have hc : ContinuousOn P D := hp.mono inter_subset_left
  have hmap : MapsTo P D M := fun _ h => h.2
  have hj' := ((hj.mono (show D ⊆ J from inter_subset_left)).aemeasurable
    (μ := volume) hd).ennreal_ofReal
  have hcw : ContinuousOn w M := fun y hy => (hw y hy).continuousWithinAt.mono hm
  have hv : ContinuousOn (fun q => |w (P q)| ^ s) D :=
    (hcw.comp hc hmap).abs.rpow_const (fun _ _ => Or.inr hexp)
  have hk : ContinuousOn (fun q => gapBaseCurvature S (P q) ^ s) D :=
    ((continuousOn_gapBaseCurvature hs).comp hc (fun _ h => hm (hmap h))).rpow_const
      (fun _ _ => Or.inr hexp)
  have hg : ContinuousOn (fun q => ‖gapBaseGradient S w (P q)‖ ^ s) D :=
    ((mass_gradient_continuous hs hm hw).comp hc hmap).rpow_const (fun _ _ => Or.inr hexp)
  exact ⟨hd,(hv.aemeasurable hd).ennreal_ofReal.mul hj',
    (((hk.mul hv).add hg).aemeasurable hd).ennreal_ofReal.mul hj'⟩

end RemovableSingularityLean.OneSidedCurvature
