/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceEnergy
public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceIntegral
import RemovableSingularityLean.LocalGeometry.LogGapJetContinuity
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local integrability and pointwise absorption for surface measure

The cutoff can cross the edge of a patch. Its two energies are integrable
on every relatively compact open piece of that patch. The pointwise bound
holds almost everywhere for the original surface measure.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {S : Set Space} {s : Set Plane} {X : Plane → Space} {p : Space}
  {Q : Space →L[ℝ] Plane} {i : Plane → Plane →ₗᵢ[ℝ] Space}
  {e : Plane → Plane ≃L[ℝ] Plane} {d : Space → Space} {A : Plane → Shape}
  {G : Space × Space → ℝ} {φ : Space → ℝ} {m L : ℝ} {r : ℝ≥0}

local notation "N" => (fun x => NormedSpace.normalize (d (X x)))
local notation "H" => (fun x => ‖d (X x)‖)
local notation "R" => (fun x => gapRaise (ContinuousLinearEquiv.symm (e x)))
local notation "F" => gapFrameDensity G X N i A
local notation "W" => gapTestJet R H

/-- Local integrability, without requiring the cutoff to vanish near
the boundary of this particular patch. -/
theorem integrableOn_gap_surface_piece {t : Set Plane}
    (hs : IsOpen s) (hX : MapsTo X s S) (hQ : ∀ x ∈ s, Q (X x - p) = x)
    (hcov : ∀ x ∈ s, X '' s ∈ 𝓝[S] (X x))
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪N x, i x v⟫ = 0)
    (hdn : ∀ x ∈ s, HasFDerivAt N ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hc : ContDiffOn ℝ 2 X s) (hinj : InjOn X s) {K : ℝ≥0} (hl : LipschitzOnWith K X s)
    (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s) (hA : ContinuousOn A s)
    (hh : ContDiffOn ℝ 1 H s) (hp : ∀ x ∈ s, 0 < H x)
    (hφ : LipschitzOnWith r φ S) (ht : IsOpen t)
    (hk : IsCompact (closure t)) (hks : closure t ⊆ s) :
    IntegrableOn (gapLogEnergy S d φ) (X '' t) (surfaceMeasure Space) ∧
    IntegrableOn (gapCutoffEnergy S d φ) (X '' t) (surfaceMeasure Space) := by
  have hts : t ⊆ s := subset_closure.trans hks
  have hi' (x) (hx : x ∈ t) : Function.Injective (fderiv ℝ X x) := by
    rw [(hdX x (hts hx)).fderiv]
    exact (i x).injective.comp (e x).injective
  simp only [integrableOn_gap_image_iff ht (hinj.mono hts) (hc.mono hts) hi']
  have hf := hφ.comp hl hX
  have hlog := hh.log (fun x hx => (hp x hx).ne')
  constructor
  · have hg := (continuousOn_gapTestJet hs he hlog).snd
    have Hc := (hf.continuousOn.pow 2).mul (hg.norm.pow 2)
    have hμ := gapParamArea_lt_top hk fun x hx =>
      (hc.contDiffAt (hs.mem_nhds (hks hx))).of_le (by decide)
    obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn (Hc.mono hks)
    have hct := IntegrableOn.of_bound hμ ((Hc.mono hks).aestronglyMeasurable hk.measurableSet) B
      ((ae_restrict_mem hk.measurableSet).mono hB)
    refine (hct.mono_set subset_closure).congr_fun ?_ ht.measurableSet
    intro x hx
    exact (gapLogEnergy_chart hs hX hQ hcov hdX hn hi (hts hx)
      ((hlog.contDiffAt (hs.mem_nhds (hts hx))).differentiableAt one_ne_zero)).symm
  · have hd := (hf.ae_differentiableWithinAt_of_mem (μ := volume)).filter_mono
      (gapParamArea_ac X t).ae_le
    refine ((integrableOn_gap_cutoff_compact hs hc he hA hf hk hks).mono_set
      subset_closure).congr_fun_ae ?_
    filter_upwards [ae_restrict_mem ht.measurableSet, hd] with x hx hdx
    exact (gapCutoffEnergy_chart hs hX hQ hcov hdX hn hi hdn (hts hx)
      ((hdx (hts hx)).differentiableAt (hs.mem_nhds (hts hx)))).symm

/-- Absorption on a patch in surface measure, with no cutoff on the
patch boundary. -/
theorem ae_gap_surface_absorption
    (hs : IsOpen s) (hX : MapsTo X s S) (hQ : ∀ x ∈ s, Q (X x - p) = x)
    (hcov : ∀ x ∈ s, X '' s ∈ 𝓝[S] (X x))
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪N x, i x v⟫ = 0)
    (hdn : ∀ x ∈ s, HasFDerivAt N ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hh : ContDiffOn ℝ 1 H s)
    (hL : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (F x) (t • W x))
    (hc : ContDiffOn ℝ 2 X s) (hinj : InjOn X s) {K : ℝ≥0} (hl : LipschitzOnWith K X s)
    (hcoeff : ∀ x ∈ s,
      let P := gapP (F x) (W x)
      P.IsSymmetric ∧ (∀ v, m * ‖v‖ ^ 2 ≤ ⟪P v, v⟫ ∧ ⟪P v, v⟫ ≤ L * ‖v‖ ^ 2) ∧
      ‖gapB (F x) (W x)‖ ≤ L * (1 + ‖A x‖) ∧ |gapC (F x) (W x)| ≤ L * (1 + ‖A x‖ ^ 2))
    (hm : 0 < m) (hp : ∀ x ∈ s, 0 < H x) (hφ : LipschitzOnWith r φ S) :
    ∀ᵐ y ∂(surfaceMeasure Space).restrict (X '' s),
      gapSurfaceVariation G S d y (gapSurfaceJet S d (gapQuotient d φ) y) +
      m / 2 * gapLogEnergy S d φ y ≤
      max (2 * L + 1) (2 * L ^ 2 + L) * gapCutoffEnergy S d φ y := by
  have hi' (x) (hx : x ∈ s) : Function.Injective (fderiv ℝ X x) := by
    rw [(hdX x hx).fderiv]
    exact (i x).injective.comp (e x).injective
  apply (ae_gap_image_iff hs hinj hc hi' _).mpr
  have hd := ((hφ.comp hl hX).ae_differentiableWithinAt_of_mem (μ := volume)).filter_mono
    (gapParamArea_ac X s).ae_le
  filter_upwards [ae_restrict_mem hs.measurableSet, hd] with x hx hdx
  exact gapSurfaceVariation_le hs hX hQ hcov hdX hn hi hdn hh hL hcoeff hm hx
    (hp x hx) ((hdx hx).differentiableAt (hs.mem_nhds hx))

end RemovableSingularityLean.LocalGeometry
