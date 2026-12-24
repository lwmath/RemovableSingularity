/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherTestGlue
public import RemovableSingularityLean.OneSidedCurvature.HigherDivUnique
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring

/-!
# Testing the divergence identity with V^η ζ²

§4. Apply the local test to a partition of the squared cutoff.
The local equations are needed only around the relative support.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory Set LocalGeometry
open scoped RealInnerProductSpace ContDiff

variable {S U : Set E3} {ζ : E3 → ℝ}

private theorem higher_gradient_square (hs : embedded_surface S) {x : E3} (hx : x ∈ S)
    (hz : ContDiff ℝ 1 ζ) :
    gapBaseGradient S (ζ ^ 2) x = (2 * ζ x) • gapBaseGradient S ζ x := by
  obtain ⟨g,hg⟩ := hs x hx
  have hd := hz.differentiable one_ne_zero x
  have h : gradient (ζ ^ 2) x = (2 * ζ x) • gradient ζ x := by
    rw [gradient, gradient, fderiv_pow 2 hd, map_smul]
    simp [two_smul, two_mul]
  rw [higher_gradient_local hs hx hg (hd.pow 2), higher_gradient_local hs hx hg hd,
    h, real_inner_smul_right, smul_sub, smul_smul]

theorem higher_test_square {V f : E3 → ℝ} {L Y : E3 → E3} {η : ℝ}
    (hs : embedded_surface S) (hp : proper_in S U)
    (hz : ContDiff ℝ 1 ζ) (hk : HasCompactSupport ζ) (hu : tsupport ζ ⊆ U)
    (hloc : ∀ x ∈ S ∩ tsupport ζ, ∃ O : Set E3, IsOpen O ∧ x ∈ O ∧
      higherLocalTest S O V f L Y η) :
    (∫ x in S ∩ U, V x ^ η * (ζ x ^ 2 * f x +
        ⟪Y x, (η * ζ x ^ 2) • L x + (2 * ζ x) • gapBaseGradient S ζ x⟫)
      ∂surfaceMeasure E3) = 0 := by
  have hsub : tsupport (ζ ^ 2) ⊆ tsupport ζ := by
    rw [sq]
    exact tsupport_mul_subset_left
  have hK := hp.isCompact_inter (hk.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hu)
  have he := higher_glue_test (V := V) (f := f) (L := L) (Y := Y) (η := η)
    hs (hz.pow 2) hK (fun x hx => hloc x ⟨hx.1,hsub hx.2⟩)
  let d := higherTestDensity S V f L Y η (ζ ^ 2)
  have heq : (∫ x in S ∩ U, d x ∂surfaceMeasure E3) = 0 := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_gap_surface hs)
      (show S ∩ U ⊆ S from inter_subset_left)]
    · exact he.2
    · exact fun _ hx => higher_test_vanish fun h => hx.2 ⟨hx.1,hu (hsub h)⟩
  refine Eq.trans (integral_congr_ae ?_) heq
  have hse : ∀ᵐ x ∂(surfaceMeasure E3).restrict (S ∩ U), x ∈ S :=
    (ae_restrict_mem (μ := surfaceMeasure E3) (measurableSet_gap_surface hs)).filter_mono
      (ae_mono (Measure.restrict_mono_set _ inter_subset_left))
  filter_upwards [hse] with x hx
  unfold d higherTestDensity
  rw [higher_gradient_square hs hx hz, Pi.pow_apply]

end RemovableSingularityLean.OneSidedCurvature
