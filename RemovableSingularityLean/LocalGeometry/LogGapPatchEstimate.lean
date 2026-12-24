/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapStationaryEquation
public import RemovableSingularityLean.LocalGeometry.LogGapWeakEstimate
public import RemovableSingularityLean.LocalGeometry.LogGapCutoffEnergy

/-!
# The logarithmic bound on one positive patch

§2. Each test may meet arbitrarily small positive heights.
The estimate is independent of the test support, of the chart frame and
of the infimum of the height there.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ
variable {X n : Plane → Space} {s : Set Plane}
  {i : Plane → Plane →ₗᵢ[ℝ] Space} {e : Plane → Plane ≃L[ℝ] Plane}
  {A : Plane → Shape} {h : Plane → ℝ}

variable {G : Space × Space → ℝ} {S T Ω Λ U : Set Space} {ε m L : ℝ}

/-- Absorption constant for the explicit bounds obtained by averaging.
Its only arguments are the lower and upper Euclidean integrand bounds. -/
@[expose] noncomputable def gapAbsorption (m L : ℝ) : ℝ :=
  max (2 * (1024 * L) + 1) (2 * (1024 * L) ^ 2 + 1024 * L) / (m / 8 / 2)

theorem gapAbsorption_pos (hm : 0 < m) (hL : 0 < L) : 0 < gapAbsorption m L := by
  unfold gapAbsorption
  positivity

/-- The gap estimate on an entire positive parameter patch, from the
two surface stationarity conditions and geometric data. -/
theorem gap_patch_estimate
    (hS : stationary (fun y v => G (y, v)) S Ω)
    (hT : stationary (fun y v => G (y, v)) T Λ)
    (hG : ∀ (y v : Space) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hs : IsOpen s) (hX : ContDiffOn ℝ 2 X s) (hn : ContDiffOn ℝ 1 n s)
    (hh : ContDiffOn ℝ 1 h s)
    (hunit : ∀ x ∈ s, ‖n x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪n x, i x v⟫ = 0)
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hdn : ∀ x ∈ s, HasFDerivAt n ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hframe : ∀ v, ContinuousOn (fun x => i x v) s)
    (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s)
    (hA : ContinuousOn A s)
    (hbase : MapsTo X s S) (hgraph : MapsTo (fun x => X x + h x • n x) s T)
    (hpos : ∀ x ∈ s, 0 < h x)
    (hε : ε ≤ 1 / 10)
    (hbound : ∀ x ∈ s, h x * (1 + ‖A x‖) + ‖gapRaise (e x).symm (fderiv ℝ h x)‖ ≤ ε)
    (hU : IsOpen U)
    (hreg : ∀ y ∈ U, ∀ r : Space, r ≠ 0 → ContDiffAt ℝ 3 G (y, r))
    (hunitG : ∀ y ∈ U, ∀ r : Space, ‖r‖ = 1 → ‖fderiv ℝ G (y, r)‖ ≤ L ∧
      ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ G) (y, r)) ≤ L ∧
      ‖iteratedFDeriv ℝ 3 G (y, r)‖ ≤ L)
    (hell : ∀ y ∈ U, ∀ r : Space, ‖r‖ = 1 → ∀ u : Space, ⟪r, u⟫ = 0 →
      m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) (y, r) (0, u) (0, u))
    (hm : 0 < m) (hL : 0 < L)
    (hsmall : 16 * L * (5 * ε) ≤ m / 2)
    (hmargin : ∀ x ∈ s, closedBall (X x) ε ⊆ U)
    (hΩ : ∀ x ∈ s, Ω ∈ 𝓝 (X x)) (hΛ : ∀ x ∈ s, Λ ∈ 𝓝 (X x + h x • n x)) :
    let R := fun x => gapRaise (e x).symm
    ∀ φ : Plane → ℝ, HasCompactSupport (s.domRestrict φ) → (∃ K, LipschitzOnWith K φ s) →
      let Z := fun x => R x (fderiv ℝ (fun y => Real.log (h y)) x)
      let D := fun x => ‖R x (fderiv ℝ φ x)‖ ^ 2 + (1 + ‖A x‖ ^ 2) * φ x ^ 2
      IntegrableOn D s (gapParamArea X) ∧
      IntegrableOn (fun x => φ x ^ 2 * ‖Z x‖ ^ 2) s (gapParamArea X) ∧
      (∫ x in s, φ x ^ 2 * ‖Z x‖ ^ 2 ∂gapParamArea X) ≤
        gapAbsorption m L * ∫ x in s, D x ∂gapParamArea X := by
  intro R φ hc hφ
  obtain ⟨K, hφ⟩ := hφ
  have ha := gap_averaged_of_stationary hS hT hG hs (hX.of_le (by decide)) hn hh hunit hi
    hdX hdn hframe he hA hbase hgraph hpos hε hbound hU hreg hunitG hell hm hL hsmall
    hmargin hΩ hΛ
  let F := gapFrameDensity G X n i A
  let w := gapTestJet R h
  have hp : s ∩ {x | 0 < h x} = s := inter_eq_self_of_subset_left (fun x hx => hpos x hx)
  have hc' (x) (_ : x ∈ s) : (∀ y ∈ connectedComponentIn s x, h y = 0) ∨
      ∀ y ∈ connectedComponentIn s x, 0 < h y :=
    Or.inr fun y hy => hpos y (connectedComponentIn_subset s x hy)
  have hen := integrableOn_gap_cutoff_energy hs hX he hA hφ hc
  refine ⟨hen, gap_estimate_of_weak (ν := volume) (P := fun x => gapP (F x) (w x))
    (B := fun x => gapB (F x) (w x)) (c := fun x => gapC (F x) (w x))
    (R := R) (a := fun x => ‖A x‖) (m := m / 8) (L := 1024 * L)
    (by positivity) (by positivity) hs hc' hφ hc ?_ ?_ ?_ ?_ ?_ hen⟩
  · rwa [hp]
  · rw [hp]
    exact gapParamArea_ac X s
  · rw [hp]
    exact ha.1
  · rw [hp]
    exact ha.2
  · exact aestronglyMeasurable_gap_log_energy hs he hh hpos hφ

end RemovableSingularityLean.LocalGeometry
