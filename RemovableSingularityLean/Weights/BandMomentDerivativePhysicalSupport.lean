/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAnnulusLip
import Mathlib.Tactic.Linarith

/-!
# Support of the scaled test in the counting region

§7. The support of the weighted test is contained in
that of the annular cutoff. Recover the physical point in the
radius comparison by inverting the dilation there.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric LocalGeometry OneSidedCurvature IntrinsicFlux

theorem band_moment_derivative_physical_support {S T V W P I : Set E3} {H d k R B : ℝ}
    {A : E3 → ℝ × ℝ → E3 × E3} {τ : E3 → ℝ → ℝ} {χ f : E3 → ℝ}
    (ht : embedded_surface T) (ho : IsOpen V) (hd : 0 < d) (hR : 0 < R)
    (hsel : FluxTurnSelection T V W H d k P A τ)
    (hf : LocallyLipschitzOn T f)
    (hbuf : ∀ y ∈ T, f y ≠ 0 → closedBall y (30*d) ⊆ V)
    (hχ : ∀ y ∈ T, f y ≠ 0 → χ y ≠ 0)
    (hcore : ∀ y ∈ closure {z ∈ T | χ z ≠ 0}, y ∈ T ∧ R • y ∈ I) :
    let D := {y ∈ T | f y ≠ 0}
    let s := fluxRadius T P d k
    (∀ x ∈ I, T.indicator χ (R⁻¹ • x) ≠ 0 →
      s (R⁻¹ • x) ≤ B*(‖x‖/R)*relativeCurvatureRadius S x) →
    (∃ L, LipschitzOnWith L f T) ∧ HasCompactSupport (T.domRestrict f) ∧
    IsCompact (closure D) ∧ closure D ⊆ T ∩ V ∧ closure D ⊆ T ∩ {y | R • y ∈ I} ∧
    ContinuousOn s (closure D) ∧
    ∀ y ∈ D, 0 < s y ∧ s y ≤ B*(‖R • y‖/R)*relativeCurvatureRadius S (R • y) := by
  intro D s hcmp
  obtain ⟨hsc,hpos⟩ := band_moment_annulus_continuous ht ho hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hsel
  obtain ⟨_,_,hl,hk,hc,_,hv,_⟩ := htest hf (fun y hy hn =>
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hbuf y hy hn))
  have hsub : D ⊆ {z ∈ T | χ z ≠ 0} := fun _ h => ⟨h.1,hχ _ h.1 h.2⟩
  have hi : closure D ⊆ T ∩ {y | R • y ∈ I} := fun y hy =>
    hcore y (closure_mono hsub hy)
  refine ⟨hl,hk,hc,hv,hi,hsc.mono hv,?_⟩
  intro y hy
  refine ⟨hpos y (hv (subset_closure hy)),?_⟩
  have h := hcmp (R • y) (hi (subset_closure hy)).2
  rw [inv_smul_smul₀ hR.ne',indicator_of_mem hy.1] at h
  exact h (hχ y hy.1 hy.2)

end RemovableSingularityLean.Weights
