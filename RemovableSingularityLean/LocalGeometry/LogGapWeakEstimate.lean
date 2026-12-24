/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGradient

/-!
# Logarithmic estimate from the averaged equation

§2. Test only on the clopen positive locus and integrate the
cutoff energy over the full parameter domain. At zero height the
derivative of the totalized logarithm vanishes by local constancy.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter MeasureTheory
open scoped Topology NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {T : E → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  {R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x} {P : ∀ x, T x →ₗ[ℝ] T x}
  {B : ∀ x, T x} {c h φ a : E → ℝ} {μ ν : Measure E} [ν.IsAddHaarMeasure]
  {U : Set E} {K : ℝ≥0} {m L : ℝ}

/-- The coefficient bounds and the weak equation are needed only on
positive components. In particular no regularity of the normal at a zero
of the displacement enters this implication. -/
theorem gap_estimate_of_weak
    (hm : 0 < m) (hL : 0 ≤ L) (hU : IsOpen U)
    (hcomp : ∀ x ∈ U, (∀ y ∈ connectedComponentIn U x, h y = 0) ∨
      ∀ y ∈ connectedComponentIn U x, 0 < h y)
    (hφ : LipschitzOnWith K φ U) (hc : HasCompactSupport (U.domRestrict φ))
    (hh : ContDiffOn ℝ 1 h (U ∩ {x | 0 < h x}))
    (hμ : μ.restrict (U ∩ {x | 0 < h x}) ≪ ν)
    (hcoeff : ∀ x ∈ U ∩ {x | 0 < h x}, (P x).IsSymmetric ∧
      (∀ v, m * ‖v‖ ^ 2 ≤ ⟪P x v, v⟫ ∧ ⟪P x v, v⟫ ≤ L * ‖v‖ ^ 2) ∧
      ‖B x‖ ≤ L * (1 + a x) ∧ |c x| ≤ L * (1 + a x ^ 2))
    (hweak : ∀ ψ : E → ℝ, HasCompactSupport ((U ∩ {x | 0 < h x}).domRestrict ψ) →
      (∃ C, LipschitzOnWith C ψ (U ∩ {x | 0 < h x})) →
      IntegrableOn (gapWeakIntegrand R P B c h ψ) (U ∩ {x | 0 < h x}) μ ∧
        (∫ x in U ∩ {x | 0 < h x}, gapWeakIntegrand R P B c h ψ x ∂μ) = 0)
    (hmeas : AEStronglyMeasurable (fun x =>
      φ x ^ 2 * ‖R x (fderiv ℝ (fun y => Real.log (h y)) x)‖ ^ 2) (μ.restrict U))
    (hen : IntegrableOn (fun x =>
      ‖R x (fderiv ℝ φ x)‖ ^ 2 + (1 + a x ^ 2) * φ x ^ 2) U μ) :
    let Z := fun x => R x (fderiv ℝ (fun y => Real.log (h y)) x)
    IntegrableOn (fun x => φ x ^ 2 * ‖Z x‖ ^ 2) U μ ∧
    (∫ x in U, φ x ^ 2 * ‖Z x‖ ^ 2 ∂μ) ≤
      max (2 * L + 1) (2 * L ^ 2 + L) / (m / 2) *
        ∫ x in U, ‖R x (fderiv ℝ φ x)‖ ^ 2 + (1 + a x ^ 2) * φ x ^ 2 ∂μ := by
  intro Z
  let s := U ∩ {x | 0 < h x}
  have hs : MeasurableSet s := (isOpen_gap_loci hU hcomp).1.measurableSet
  have hr : (μ.restrict U).restrict s = μ.restrict s :=
    Measure.restrict_restrict_of_subset inter_subset_left
  obtain ⟨ht, hv⟩ := logGapTest_of_weak_equation hU hcomp hφ hc hh hμ hweak
  refine integral_logGap_le_of_test (μ := μ.restrict U) (Z := Z) (d := fun x => R x (fderiv ℝ φ x))
    (P := P) (B := B) (h := h) (c := c) (a := a) (φ := φ) hm hL hs ?_ ?_ ?_ ?_ hmeas hen
  · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx hxs
    have hz := (hcomp x hx).resolve_right fun hp => hxs ⟨hx, hp x (mem_connectedComponentIn hx)⟩
    have he : (fun y => Real.log (h y)) =ᶠ[𝓝 x] fun _ => Real.log 0 :=
      (hU.connectedComponentIn.eventually_mem (mem_connectedComponentIn hx)).mono
        fun y hy => congrArg Real.log (hz y hy)
    unfold Z
    rw [he.fderiv_eq, fderiv_fun_const, Pi.zero_apply, map_zero]
  · rw [hr]
    filter_upwards [ae_restrict_mem hs] with x hx
    obtain ⟨hp, hP, hB, hc'⟩ := hcoeff x hx
    exact ⟨hx.2, hp, hP, hB, (le_abs_self _).trans hc'⟩
  · unfold IntegrableOn
    rw [hr]
    exact ht
  · rw [hr]
    exact hv

end RemovableSingularityLean.LocalGeometry
