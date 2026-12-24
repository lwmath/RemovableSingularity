/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfacePiece
public import RemovableSingularityLean.LocalGeometry.LogGapSheetData

/-!
# Obtaining an open cover from the two stationary sheets

For each positive point choose a base equation and a local comparison
sheet. Both stationarity domains may depend on the point. The numerical
smallness and ellipticity bounds are the same for every member.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {S U B T Ω Λ : Set Space} {p : Space} {f : Space → ℝ}
  {d : Space → Space} {G : Space × Space → ℝ} {m L ε ρ : ℝ}

/-- Local first variation, additivity of jets, the energy estimates
and Lipschitz control of the height in a single ambient neighborhood. -/
theorem exists_gap_surface_member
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
    (hρ : 0 < ρ) (hερ : ε ≤ ρ) (hball : ball p (2 * ρ) ⊆ U)
    (hsub : S ⊆ B) (hf : defines_surface_at 2 f S p) (hp : p ∈ S)
    (hd : ContDiffWithinAt ℝ 1 d S p) (hp' : d p ≠ 0)
    (ho : ∀ᶠ y in 𝓝[S] p, ∀ v, fderiv ℝ f y v = 0 → ⟪d y, v⟫ = 0)
    (ht : ∀ᶠ y in 𝓝[S] p, y + d y ∈ T)
    (hΩ : Ω ∈ 𝓝 p) (hΛ : Λ ∈ 𝓝 (p + d p))
    (hb : ∀ y ∈ S, ‖d y‖ * (1 + gapTangentialCurvature S d y) +
      ‖gapTangentialGradient S (NormedSpace.normalize (d y)) (fun z => ‖d z‖) y‖ ≤ ε) :
    (∃ K, ∃ t ∈ 𝓝[S] p, LipschitzOnWith K (fun y => ‖d y‖) t) ∧
    ∃ O : Set Space, IsOpen O ∧ p ∈ O ∧
    (∀ η : Space → ℝ, (∃ J, LipschitzOnWith J η S) →
      ∀ k : Set Space, IsCompact k → k ⊆ S ∩ O → (∀ y ∈ S, η y ≠ 0 → y ∈ k) →
      let V := fun y => gapSurfaceVariation G S d y (gapSurfaceJet S d η y)
      IntegrableOn V (S ∩ O) (surfaceMeasure Space) ∧
        (∫ y in S ∩ O, V y ∂surfaceMeasure Space) = 0) ∧
    (∀ (u : Finset S) (η : u → Space → ℝ) (ψ : Space → ℝ),
      (∀ j, ∃ J, LipschitzOnWith J (η j) S) → (∃ J, LipschitzOnWith J ψ S) →
      (∀ y ∈ S, ∑ j, η j y = ψ y) →
      ∀ᵐ y ∂(surfaceMeasure Space).restrict (S ∩ O),
        ∑ j, gapSurfaceJet S d (η j) y = gapSurfaceJet S d ψ y) ∧
    ∀ φ : Space → ℝ, (∃ J, LipschitzOnWith J φ S) →
      (IntegrableOn (gapLogEnergy S d φ) (S ∩ O) (surfaceMeasure Space) ∧
       IntegrableOn (gapCutoffEnergy S d φ) (S ∩ O) (surfaceMeasure Space)) ∧
      ∀ᵐ y ∂(surfaceMeasure Space).restrict (S ∩ O),
        gapSurfaceVariation G S d y (gapSurfaceJet S d (gapQuotient d φ) y) +
          m / 8 / 2 * gapLogEnergy S d φ y ≤
          max (2 * (1024 * L) + 1) (2 * (1024 * L) ^ 2 + 1024 * L) * gapCutoffEnergy S d φ y := by
  obtain ⟨X, u, Q, i, e, hu, h0, hx, hc, hinj, hQ, hcov, hbase, hgraph, hn, hh,
      hpos, hunitN, hi, hframe, he, hA, hdX, hdn⟩ :=
    exists_gap_sheet_data hf hp hd hp' ho ht
  let n := fun x => NormedSpace.normalize (d (X x))
  let h := fun x => ‖d (X x)‖
  let Y := fun x => X x + h x • n x
  have hy : Y 0 = p + d p := by simp only [Y, h, n, NormedSpace.norm_smul_normalize, hx]
  have hY : ContinuousOn Y u := hc.continuousOn.add (hh.continuousOn.smul hn.continuousOn)
  have hΛ' : Λ ∈ 𝓝 (Y 0) := by rwa [hy]
  obtain ⟨s, hs, hs0, hsu, ⟨K, hl⟩, hrel, hmarg, hΩs, hΛs⟩ :=
    exists_gap_interior hu h0 hx hc hQ (hcov u (hu.mem_nhds h0)) hY hΩ hΛ' hρ hball
  have hXs : MapsTo X s S := fun _ ha => hbase (hsu ha)
  have hQs := fun x (ha : x ∈ s) => hQ x (hsu ha)
  obtain ⟨t, O, ht', _, htc, hts, hO, hpO, him, hcov'⟩ :=
    exists_gap_surface_piece hs hs0 hx hXs hQs hrel
  refine ⟨?_, O, hO, hpO, ?_⟩
  · have H := gap_height_lipschitz_at (h := fun y => ‖d y‖)
      hs hs0 hQs (hrel _ hs0) (hh.mono hsu)
    rwa [hx] at H
  · rw [him]
    exact gap_surface_piece (i := i) (e := e) (A := gapShape n i e) hS hT hg hU hreg
      hunit hell hm hL hε' hε hs hXs hQs hrel (fun x ha => hdX x (hsu ha))
      (fun x ha => hunitN x (hsu ha)) (fun x ha => hi x (hsu ha)) (fun x ha => hdn x (hsu ha))
      (hc.mono hsu) (hinj.mono hsu) hl (fun v => (he v).mono hsu) (hA.mono hsu)
      (hh.mono hsu) (fun x ha => hpos x (hsu ha)) (hn.mono hsu)
      (fun v => (hframe v).mono hsu) (fun _ ha => hsub (hXs ha))
      (fun _ ha => hgraph (hsu ha))
      (fun x ha => (closedBall_subset_closedBall hερ).trans (hmarg x ha))
      hΩs hΛs hb ht' htc hts hcov'

end RemovableSingularityLean.LocalGeometry
