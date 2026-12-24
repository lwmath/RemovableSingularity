/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGradient
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Rademacher

/-!
# The gap test in surface coordinates

§2. A locally Lipschitz parametrization takes
coordinate null sets to Hausdorff null sets. This gives differentiability
of the cutoff in coordinates almost everywhere for surface area.
The conversion from a covector uses the inner product in the tangent
space, which can vary with the point.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Topology Filter
open scoped NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Tangent

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]

/-- Pull a coordinate covector back by the coordinate differential `J` on
the tangent space, then take its Riesz representative in the base metric. -/
@[expose] noncomputable def gapRaise (J : T ≃L[ℝ] E) : (E →L[ℝ] ℝ) →ₗ[ℝ] T where
  toFun ω := (InnerProductSpace.toDual ℝ T).symm (ω.comp J.toContinuousLinearMap)
  map_add' ω η := by
    rw [← map_add]
    rfl
  map_smul' r ω := by
    change _ = r • _
    rw [← map_smul]
    rfl

/-- Characterization of the tangent vector against every tangent direction. -/
theorem inner_gapRaise (J : T ≃L[ℝ] E) (ω : E →L[ℝ] ℝ) (v : T) :
    ⟪gapRaise J ω, v⟫ = ω (J v) :=
  InnerProductSpace.toDual_symm_apply

end Tangent

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Y : Type*} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {s : Set E} {F : E → Y} {φ : Y → ℝ} {K : ℝ≥0}

private theorem ae_chart_differentiable (hs : IsOpen s) (hF : LocallyLipschitzOn s F)
    (hφ : LipschitzOnWith K φ (F '' s)) :
    ∀ᵐ y ∂(μH[Module.finrank ℝ E] : Measure Y),
      ∀ x ∈ s, F x = y → DifferentiableAt ℝ (φ ∘ F) x := by
  have hlocal (x) (hx : x ∈ s) :
      ∃ (C : ℝ≥0) (t : Set E), t ∈ 𝓝[s] x ∧ IsOpen t ∧ t ⊆ s ∧ LipschitzOnWith C F t := by
    obtain ⟨C, u, hu, hC⟩ := hF hx
    rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at hu
    exact ⟨C, interior u ∩ s, inter_mem (mem_nhdsWithin_of_mem_nhds
      (interior_mem_nhds.mpr hu)) self_mem_nhdsWithin, isOpen_interior.inter hs,
      inter_subset_right, hC.mono (inter_subset_left.trans interior_subset)⟩
  choose! C t ht ho hts hC using hlocal
  obtain ⟨u, hus, huc, hu⟩ := TopologicalSpace.countable_cover_nhdsWithin ht
  have hgood : ∀ᵐ y ∂(μH[Module.finrank ℝ E] : Measure Y),
      ∀ z ∈ u, ∀ x ∈ t z, F x = y → DifferentiableAt ℝ (φ ∘ F) x := by
    refine (ae_ball_iff huc).2 fun z hz => ?_
    have hL := hC z (hus hz)
    have hcomp := hφ.comp hL (fun x hx => mem_image_of_mem F (hts z (hus hz) hx))
    let bad := {x ∈ t z | ¬ DifferentiableAt ℝ (φ ∘ F) x}
    have hnull : μH[Module.finrank ℝ E] bad = 0 := by
      apply measure_mono_null _ (ae_iff.mp
        (hcomp.ae_differentiableWithinAt_of_mem (μ := μH[Module.finrank ℝ E])))
      exact fun x hx hd => hx.2 ((hd hx.1).differentiableAt ((ho z (hus hz)).mem_nhds hx.1))
    have him : μH[Module.finrank ℝ E] (F '' bad) = 0 := by
      refine nonpos_iff_eq_zero.mp ((hL.mono (show bad ⊆ t z from fun _ hx => hx.1)
        |>.hausdorffMeasure_image_le (by positivity)).trans ?_)
      rw [hnull, mul_zero]
    apply ae_iff.mpr
    refine measure_mono_null ?_ him
    intro y hy
    by_contra hn
    exact hy fun x hx hxy => by_contra fun hd => hn ⟨x, ⟨hx, hd⟩, hxy⟩
  filter_upwards [hgood] with y hy x hx hxy
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hu hx)
  exact hy z hz x hxz hxy

/-- The gap gradient for area-a.e. point in a parametrized positive patch.
Use the actual coordinate differential for `J`. The statement holds for
any measure absolutely continuous with respect to the corresponding
Hausdorff measure, including its area normalization and restrictions. -/
theorem ae_gap_test_chart {μ : Measure Y} {h : Y → ℝ}
    {T : E → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
    [∀ x, CompleteSpace (T x)] (J : ∀ x ∈ s, T x ≃L[ℝ] E)
    (hμ : μ ≪ μH[Module.finrank ℝ E]) (hs : IsOpen s) (hF : LocallyLipschitzOn s F)
    (hp : ∀ x ∈ s, 0 < h (F x)) (hh : ContDiffOn ℝ 1 (h ∘ F) s)
    (hφ : LipschitzOnWith K φ (F '' s)) :
    ∀ᵐ y ∂μ, ∀ x, ∀ hx : x ∈ s, F x = y →
      let grad := fun f : Y → ℝ => gapRaise (J x hx) (fderiv ℝ (f ∘ F) x)
      DifferentiableAt ℝ (φ ∘ F) x ∧
      DifferentiableAt ℝ ((fun p => φ p ^ 2 / h p) ∘ F) x ∧
      grad h = h y • grad (Real.log ∘ h) ∧
      grad (fun p => φ p ^ 2 / h p) =
        (h y)⁻¹ • ((2 * φ y) • grad φ - φ y ^ 2 • grad (Real.log ∘ h)) := by
  filter_upwards [(ae_chart_differentiable hs hF hφ).filter_mono hμ.ae_le] with y hy x hx hxy
  subst y
  have hd := (hh.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  obtain ⟨he, hq⟩ := gap_test_hasFDerivAt (h := h ∘ F) (φ := φ ∘ F)
    (hp x hx) hd (hy x hx rfl)
  refine ⟨hy x hx rfl, hq.differentiableAt, ?_, ?_⟩
  · change gapRaise (J x hx) (fderiv ℝ (h ∘ F) x) = _
    rw [he, map_smul]
    rfl
  · change gapRaise (J x hx) (fderiv ℝ (fun z => (φ ∘ F) z ^ 2 / (h ∘ F) z) x) = _
    rw [hq.fderiv, map_smul, map_sub, map_smul, map_smul]
    rfl

section ParametrizedSurface

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- At a regular parameter value the tangent plane is the range of the
differential. Its inverse on that range gives the coordinate differential. -/
@[expose] noncomputable def gapSurfaceGradient (G : E → V) (x : E)
    (hi : Function.Injective (fderiv ℝ G x)) (f : V → ℝ) :
    (fderiv ℝ G x).toLinearMap.range :=
  gapRaise (LinearEquiv.ofInjective (fderiv ℝ G x).toLinearMap hi).toContinuousLinearEquiv.symm
    (fderiv ℝ (f ∘ G) x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pairing with the image of any parameter direction recovers the
directional differential of the pullback. -/
theorem inner_gapSurfaceGradient (G : E → V) (x : E)
    (hi : Function.Injective (fderiv ℝ G x)) (f : V → ℝ) (v : E) :
    ⟪gapSurfaceGradient G x hi f, (fderiv ℝ G x).rangeRestrict v⟫ =
      fderiv ℝ (f ∘ G) x v := by
  let e := (LinearEquiv.ofInjective (fderiv ℝ G x).toLinearMap hi).toContinuousLinearEquiv
  unfold gapSurfaceGradient
  rw [inner_gapRaise]
  exact congrArg (fderiv ℝ (f ∘ G) x) (e.symm_apply_apply v)

/-- Positive regular surface patch, using normalized two-dimensional
Hausdorff measure. For each preimage the gradient is computed in its
own tangent plane. No global injectivity or global Lipschitz bound on
the parametrization is required. -/
theorem ae_gap_test_surface [MeasurableSpace V] [BorelSpace V]
    {G : E → V} {g f : V → ℝ} (hdim : Module.finrank ℝ E = 2) (hs : IsOpen s)
    (hG : ContDiffOn ℝ 1 G s) (hi : ∀ x ∈ s, Function.Injective (fderiv ℝ G x))
    (hp : ∀ x ∈ s, 0 < g (G x)) (hg : ContDiffOn ℝ 1 (g ∘ G) s)
    (hf : LipschitzOnWith K f (G '' s)) :
    ∀ᵐ y ∂(ENNReal.ofReal (Real.pi / 4) • (μH[2] : Measure V)).restrict (G '' s),
      ∀ x, ∀ hx : x ∈ s, G x = y →
      let grad := gapSurfaceGradient G x (hi x hx)
      DifferentiableAt ℝ (f ∘ G) x ∧
      DifferentiableAt ℝ ((fun p => f p ^ 2 / g p) ∘ G) x ∧
      grad g = g y • grad (Real.log ∘ g) ∧
      grad (fun p => f p ^ 2 / g p) =
        (g y)⁻¹ • ((2 * f y) • grad f - f y ^ 2 • grad (Real.log ∘ g)) := by
  have hL : LocallyLipschitzOn s G := by
    intro x hx
    obtain ⟨C, t, ht, hC⟩ := (hG.contDiffAt (hs.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  have harea : ENNReal.ofReal (Real.pi / 4) • (μH[2] : Measure V) ≪ μH[Module.finrank ℝ E] := by
    rw [hdim, Nat.cast_ofNat]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  apply ae_restrict_of_ae
  exact ae_gap_test_chart (T := fun x => (fderiv ℝ G x).toLinearMap.range)
    (fun x hx => (LinearEquiv.ofInjective (fderiv ℝ G x).toLinearMap
      (hi x hx)).toContinuousLinearEquiv.symm) harea hs hL hp hg hf

end ParametrizedSurface

end RemovableSingularityLean.LocalGeometry
