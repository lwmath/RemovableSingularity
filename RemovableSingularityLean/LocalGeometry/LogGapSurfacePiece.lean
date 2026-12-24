/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSmall
public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceDomain

/-!
# Surface estimates on one member of the cover

Use a smaller patch for both the localized weak equation and the
almost-everywhere bound. The larger parameter chart gives integrability
for tests that meet the boundary of the smaller patch.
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
  {G : Space × Space → ℝ} {m L ε : ℝ} {U B T Ω Λ : Set Space}

local notation "N" => (fun x => NormedSpace.normalize (d (X x)))
local notation "H" => (fun x => ‖d (X x)‖)
local notation "R" => (fun x => gapRaise (ContinuousLinearEquiv.symm (e x)))
local notation "F" => gapFrameDensity G X N i A
local notation "W" => gapTestJet R H

/-- All conclusions refer to the same image, including the area measure
and the exceptional sets in the additivity and absorption assertions. -/
theorem gap_surface_piece {t : Set Plane}
    (hS : stationary (fun y v => G (y, v)) B Ω)
    (hT : stationary (fun y v => G (y, v)) T Λ)
    (hg : ∀ (y v : Space) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hU : IsOpen U)
    (hreg : ∀ y ∈ U, ∀ r : Space, r ≠ 0 → ContDiffAt ℝ 3 G (y, r))
    (hunit : ∀ y ∈ U, ∀ r : Space, ‖r‖ = 1 → ‖fderiv ℝ G (y, r)‖ ≤ L ∧
      ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ G) (y, r)) ≤ L ∧
      ‖iteratedFDeriv ℝ 3 G (y, r)‖ ≤ L)
    (hell : ∀ y ∈ U, ∀ r : Space, ‖r‖ = 1 → ∀ u : Space, ⟪r, u⟫ = 0 →
      m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) (y, r) (0, u) (0, u))
    (hm : 0 < m) (hL : 0 < L)
    (hε' : ε ≤ 1 / 10) (hε : 16 * L * (5 * ε) ≤ m / 2)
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
    (hN : ContDiffOn ℝ 1 N s) (hframe : ∀ v, ContinuousOn (fun x => i x v) s)
    (hbase : MapsTo X s B) (hgraph : MapsTo (fun x => X x + H x • N x) s T)
    (hmargin : ∀ x ∈ s, closedBall (X x) ε ⊆ U)
    (hΩ : ∀ x ∈ s, Ω ∈ 𝓝 (X x)) (hΛ : ∀ x ∈ s, Λ ∈ 𝓝 (X x + H x • N x))
    (hb : ∀ y ∈ S, ‖d y‖ * (1 + gapTangentialCurvature S d y) +
      ‖gapTangentialGradient S (NormedSpace.normalize (d y)) (fun z => ‖d z‖) y‖ ≤ ε)
    (ht : IsOpen t) (hk : IsCompact (closure t)) (hks : closure t ⊆ s)
    (hrel : ∀ x ∈ t, X '' t ∈ 𝓝[S] (X x)) :
    (∀ η : Space → ℝ, (∃ J, LipschitzOnWith J η S) →
      ∀ k : Set Space, IsCompact k → k ⊆ X '' t → (∀ y ∈ S, η y ≠ 0 → y ∈ k) →
      let V := fun y => gapSurfaceVariation G S d y (gapSurfaceJet S d η y)
      IntegrableOn V (X '' t) (surfaceMeasure Space) ∧
        (∫ y in X '' t, V y ∂surfaceMeasure Space) = 0) ∧
    (∀ (u : Finset S) (η : u → Space → ℝ) (ψ : Space → ℝ),
      (∀ j, ∃ J, LipschitzOnWith J (η j) S) → (∃ J, LipschitzOnWith J ψ S) →
      (∀ y ∈ S, ∑ j, η j y = ψ y) →
      ∀ᵐ y ∂(surfaceMeasure Space).restrict (X '' t),
        ∑ j, gapSurfaceJet S d (η j) y = gapSurfaceJet S d ψ y) ∧
    ∀ φ : Space → ℝ, (∃ J, LipschitzOnWith J φ S) →
      (IntegrableOn (gapLogEnergy S d φ) (X '' t) (surfaceMeasure Space) ∧
       IntegrableOn (gapCutoffEnergy S d φ) (X '' t) (surfaceMeasure Space)) ∧
      ∀ᵐ y ∂(surfaceMeasure Space).restrict (X '' t),
        gapSurfaceVariation G S d y (gapSurfaceJet S d (gapQuotient d φ) y) +
          m / 8 / 2 * gapLogEnergy S d φ y ≤
          max (2 * (1024 * L) + 1) (2 * (1024 * L) ^ 2 + 1024 * L) * gapCutoffEnergy S d φ y := by
  have hw := gap_small_in_frame hs hX hQ hcov hdX hn hi hdn hh hb
  have hseg := gap_segment_in_frame (e := e) (A := A) hg hU hreg hunit hell hm hL hε' hε
    hmargin hn hi hw
  have ht' : t ⊆ s := subset_closure.trans hks
  have ha := gap_averaged_of_stationary (A := A) (e := e) (i := i) (h := H) (n := N)
    hS hT hg ht ((hc.mono ht').of_le (by decide)) (hN.mono ht') (hh.mono ht')
    (fun x hx => hn x (ht' hx)) (fun x hx => hi x (ht' hx))
    (fun x hx => hdX x (ht' hx)) (fun x hx => hdn x (ht' hx))
    (fun v => (hframe v).mono ht') (fun v => (he v).mono ht') (hA.mono ht')
    (fun _ hx => hbase (ht' hx)) (fun _ hx => hgraph (ht' hx)) (fun _ hx => hp _ (ht' hx))
    hε' (fun x hx => hw x (ht' hx)) hU hreg hunit hell hm hL hε
    (fun x hx => hmargin x (ht' hx)) (fun x hx => hΩ x (ht' hx)) (fun x hx => hΛ x (ht' hx))
  have hXt : MapsTo X t S := fun _ hx => hX (ht' hx)
  have hQt := fun x (hx : x ∈ t) => hQ x (ht' hx)
  have hdXt := fun x (hx : x ∈ t) => hdX x (ht' hx)
  have hnt := fun x (hx : x ∈ t) => hn x (ht' hx)
  have hit := fun x (hx : x ∈ t) => hi x (ht' hx)
  have hdnt := fun x (hx : x ∈ t) => hdn x (ht' hx)
  have hst := fun x (hx : x ∈ t) => hseg x (ht' hx)
  refine ⟨?_, ?_, ?_⟩
  · rintro η ⟨J, hη⟩ k hkc hkt hsupp
    exact integral_gapSurfaceVariation ht hXt hQt hrel hdXt hnt hit hdnt (hh.mono ht') hst
      (hc.mono ht') (hinj.mono ht') (hl.mono ht') ha.2 hη hkc hkt hsupp
  · rintro u η ψ hη ⟨J, hψ⟩ heq
    exact ae_gapSurfaceJet_sum ht (hc.mono ht') (hl.mono ht') hXt hQt hrel hdXt hnt hit
      hη hψ heq
  · rintro φ ⟨J, hφ⟩
    exact ⟨integrableOn_gap_surface_piece hs hX hQ hcov hdX hn hi hdn hc hinj hl he hA hh hp
      hφ ht hk hks, ae_gap_surface_absorption ht hXt hQt hrel hdXt hnt hit hdnt (hh.mono ht')
      hst (hc.mono ht') (hinj.mono ht') (hl.mono ht') ha.1 (by positivity)
      (fun x hx => hp x (ht' hx)) hφ⟩

end RemovableSingularityLean.LocalGeometry
