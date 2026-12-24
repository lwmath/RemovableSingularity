/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceVariation
public import RemovableSingularityLean.LocalGeometry.LogGapImage
import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.Compactness.Lindelof

/-!
# Adding the surface jets of Lipschitz tests

§2. Differentiate the finite sum in
coordinates on a common set of full area. In the ambient space only the
tangential gradient is needed, so the result does not require uniqueness
of the full derivative relative to the surface.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace

/-- Patch an almost-everywhere statement on a relative open cover. The
index set need not be countable, and the surface need not be measurable. -/
theorem ae_restrict_of_open_cover {α ι : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {O : ι → Set α} {p : α → Prop} (ho : ∀ j, IsOpen (O j))
    (hcover : S ⊆ ⋃ j, O j) (h : ∀ j, ∀ᵐ y ∂μ.restrict (S ∩ O j), p y) :
    ∀ᵐ y ∂μ.restrict S, p y := by
  obtain ⟨r, hr, hc⟩ := IsLindelof.of_coe.elim_countable_subcover O ho hcover
  have hs : S ⊆ ⋃ j ∈ r, S ∩ O j := by
    intro y hy
    obtain ⟨j, hj, hjy⟩ := mem_iUnion₂.mp (hc hy)
    exact mem_iUnion₂.mpr ⟨j, hj, hy, hjy⟩
  exact ae_restrict_of_ae_restrict_of_subset hs
    ((ae_restrict_biUnion_iff (fun j => S ∩ O j) hr p).mpr fun j _ => h j)

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S : Set Space} {s : Set Plane} {X : Plane → Space} {p : Space}
  {P : Space →L[ℝ] Plane} {i : Plane → Plane →ₗᵢ[ℝ] Space}
  {e : Plane → Plane ≃L[ℝ] Plane} {d : Space → Space}
  {K L : ℝ≥0} {ψ : Space → ℝ} {ι : Type*} [Fintype ι] {η : ι → Space → ℝ}

local notation "N" => (fun x => NormedSpace.normalize (d (X x)))

private theorem ae_gap_surface_pullback (hs : IsOpen s) (hL : LipschitzOnWith L X s)
    (hX : MapsTo X s S) (hψ : LipschitzOnWith K ψ S) :
    ∀ᵐ x ∂(gapParamArea X).restrict s, DifferentiableAt ℝ (ψ ∘ X) x := by
  have hd := ((hψ.comp hL hX).ae_differentiableWithinAt_of_mem (μ := volume)).filter_mono
    (gapParamArea_ac X s).ae_le
  filter_upwards [ae_restrict_mem hs.measurableSet, hd] with x hx hdx
  exact (hdx hx).differentiableAt (hs.mem_nhds hx)

/-- On a regular patch the jet of a finite sum of Lipschitz tests is the
sum of the individual jets almost everywhere for normalized surface area. -/
theorem ae_gapSurfaceJet_sum (hs : IsOpen s) (hc : ContDiffOn ℝ 2 X s)
    (hL : LipschitzOnWith L X s) (hX : MapsTo X s S) (hP : ∀ x ∈ s, P (X x - p) = x)
    (hcov : ∀ x ∈ s, X '' s ∈ 𝓝[S] (X x))
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪N x, i x v⟫ = 0)
    (hη : ∀ j, ∃ B, LipschitzOnWith B (η j) S) (hψ : LipschitzOnWith K ψ S)
    (hsum : ∀ y ∈ S, ∑ j, η j y = ψ y) :
    ∀ᵐ y ∂(surfaceMeasure Space).restrict (X '' s),
      ∑ j, gapSurfaceJet S d (η j) y = gapSurfaceJet S d ψ y := by
  have hinj : InjOn X s := by
    intro x hx z hz h
    exact (hP x hx).symm.trans ((congrArg (fun w => P (w - p)) h).trans (hP z hz))
  have hreg (x) (hx : x ∈ s) : Function.Injective (fderiv ℝ X x) := by
    rw [(hdX x hx).fderiv]
    exact (i x).injective.comp (e x).injective
  apply (ae_gap_image_iff hs hinj hc hreg _).mpr
  have hd (j) : ∀ᵐ x ∂(gapParamArea X).restrict s, DifferentiableAt ℝ (η j ∘ X) x := by
    obtain ⟨_, hj⟩ := hη j
    exact ae_gap_surface_pullback hs hL hX hj
  filter_upwards [ae_restrict_mem hs.measurableSet, ae_all_iff.mpr hd,
    ae_gap_surface_pullback hs hL hX hψ] with x hx hdx hψx
  have heq : ψ ∘ X =ᶠ[𝓝 x] fun z => ∑ j, (η j ∘ X) z :=
    (hs.eventually_mem hx).mono fun _ hz => (hsum _ (hX hz)).symm
  have hd' : ∀ j ∈ Finset.univ, DifferentiableAt ℝ (η j ∘ X) x := fun j _ => hdx j
  have hjet (f : Space → ℝ) (hf : DifferentiableAt ℝ (f ∘ X) x) :
      gapSurfaceJet S d f (X x) =
        (f (X x), i x (gapRaise (e x).symm (fderiv ℝ (f ∘ X) x))) :=
    Prod.ext rfl (gapTangentialGradient_chart hs hx hX hP (hcov x hx) (hdX x hx)
      (hn x hx) (hi x hx) hf)
  simp_rw [fun j => hjet (η j) (hdx j), hjet ψ hψx, heq.fderiv_eq, fderiv_fun_sum hd']
  exact Prod.ext (by simp only [Prod.fst_sum, hsum _ (hX hx)])
    (by simp only [Prod.snd_sum, map_sum])

end RemovableSingularityLean.LocalGeometry
