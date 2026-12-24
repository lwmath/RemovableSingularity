/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSheetData
public import RemovableSingularityLean.LocalGeometry.LogGapSheetEuler

/-!
# Euler equations and isolated windows in the constructed chart

Euclidean form of §2. Start with a defining function for
the base and a C¹ normal displacement on it. Choose the chart and its
frame before imposing the numerical height bound in those coordinates.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S T : Set Space} {p : Space} {F : Space → ℝ} {d : Space → Space}
  {G : Space × Space → ℝ} {Ω Λ : Set Space}

/-- At a positive displacement obtain a chart around the specified point,
disjoint windows inside the two stationarity domains for arbitrarily small
parameter neighborhoods, and the two weak equations on the open chart. -/
theorem exists_gap_stationary_chart
    (hF : defines_surface_at 2 F S p) (hp : p ∈ S)
    (hd : ContDiffWithinAt ℝ 1 d S p) (hp' : d p ≠ 0)
    (hperp : ∀ᶠ y in 𝓝[S] p, ∀ v, fderiv ℝ F y v = 0 → ⟪d y, v⟫ = 0)
    (hT : ∀ᶠ y in 𝓝[S] p, y + d y ∈ T)
    (hstat : stationary (fun y v => G (y, v)) S Ω)
    (hstat' : stationary (fun y v => G (y, v)) T Λ)
    (hΩ : Ω ∈ 𝓝 p) (hΛ : Λ ∈ 𝓝 (p + d p))
    (hG : ∀ (y v : Space) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hreg : ∀ y ∈ Ω ∪ Λ, ∀ v : Space, v ≠ 0 → ContDiffAt ℝ 1 G (y, v)) :
    ∃ (X : Plane → Space) (s : Set Plane) (P : Space →L[ℝ] Plane)
      (i : Plane → Plane →ₗᵢ[ℝ] Space) (e : Plane → Plane ≃L[ℝ] Plane),
      let n := fun x => NormedSpace.normalize (d (X x))
      let h := fun x => ‖d (X x)‖
      let A := gapShape n i e
      let Y := fun x => X x + h x • n x
      let R := fun x => gapRaise (e x).symm
      let L := gapFrameDensity G X n i A
      IsOpen s ∧ 0 ∈ s ∧ X 0 = p ∧ ContDiffOn ℝ 2 X s ∧ InjOn X s ∧
      (∀ x ∈ s, P (X x - p) = x) ∧ (∀ u ∈ 𝓝 (0 : Plane), X '' u ∈ 𝓝[S] p) ∧
      MapsTo X s S ∧ MapsTo Y s T ∧
      ContDiffOn ℝ 1 n s ∧ ContDiffOn ℝ 1 h s ∧ (∀ x ∈ s, 0 < h x) ∧
      (∀ x ∈ s, ‖n x‖ = 1) ∧ (∀ x ∈ s, ∀ v, ⟪n x, i x v⟫ = 0) ∧
      (∀ v, ContinuousOn (fun x => i x v) s) ∧
      (∀ v, ContinuousOn (fun x => (e x).symm v) s) ∧ ContinuousOn A s ∧
      (∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
        (e x).toContinuousLinearMap) x) ∧
      (∀ x ∈ s, HasFDerivAt n ((i x).toContinuousLinearMap.comp
        ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp
          (e x).toContinuousLinearMap)) x) ∧
      (∀ ε : ℝ, ε ≤ 1 / 10 →
        (∀ x ∈ s, h x * (1 + ‖A x‖) + ‖R x (fderiv ℝ h x)‖ ≤ ε) →
        (∀ U W : Set Plane, U ∈ 𝓝 (0 : Plane) → W ∈ 𝓝 (0 : Plane) →
        ∃ (D : Set Plane) (V Z : Set Space), IsOpen D ∧ (0 : Plane) ∈ D ∧ IsCompact (closure D) ∧
          closure D ⊆ (U ∩ s) ∩ (W ∩ s) ∧ InjOn X (closure D) ∧ InjOn Y (closure D) ∧ Disjoint V Z ∧
          IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ Ω ∧
          X '' closure D ⊆ V ∧ S ∩ V ⊆ X '' (U ∩ s) ∧
          IsOpen Z ∧ IsCompact (closure Z) ∧ closure Z ⊆ Λ ∧
          Y '' closure D ⊆ Z ∧ T ∩ Z ⊆ Y '' (W ∩ s)) ∧
        ∀ ψ : Plane → ℝ, HasCompactSupport (s.domRestrict ψ) → ContDiffOn ℝ 1 ψ s →
          (IntegrableOn (gapEulerIntegrand R L (gapTestJet R h) ψ) s (gapParamArea X) ∧
            (∫ y in s, gapEulerIntegrand R L (gapTestJet R h) ψ y ∂gapParamArea X) = 0) ∧
          (IntegrableOn (gapEulerIntegrand R L 0 ψ) s (gapParamArea X) ∧
            (∫ y in s, gapEulerIntegrand R L 0 ψ y ∂gapParamArea X) = 0)) := by
  obtain ⟨X, u, P, i, e, hu, h0, hx, hX, hinj, hP, hcov, hbase, hgraph, hn, hh,
      hpos, hunit, hi, hframe, he, hA, hdX, hdn⟩ :=
    exists_gap_sheet_data hF hp hd hp' hperp hT
  let n := fun x => NormedSpace.normalize (d (X x))
  let h := fun x => ‖d (X x)‖
  let Y := fun x => X x + h x • n x
  have hy : Y 0 = p + d p := by
    simp only [Y, h, n, NormedSpace.norm_smul_normalize, hx]
  have hc : ContinuousOn Y u := hX.continuousOn.add (hh.continuousOn.smul hn.continuousOn)
  have hΩ' : Ω ∈ 𝓝 (X 0) := hx.symm ▸ hΩ
  have hΛ' : Λ ∈ 𝓝 (Y 0) := hy.symm ▸ hΛ
  have h0u := hu.mem_nhds h0
  obtain ⟨s, hs', hs, hs0⟩ := mem_nhds_iff.mp
    (inter_mem h0u (inter_mem
      ((hX.continuousOn.continuousAt h0u).preimage_mem_nhds (interior_mem_nhds.mpr hΩ'))
      ((hc.continuousAt h0u).preimage_mem_nhds (interior_mem_nhds.mpr hΛ'))))
  have hsu : s ⊆ u := hs'.trans inter_subset_left
  have hXs : ContDiffOn ℝ 1 X u := hX.of_le (by decide)
  refine ⟨X, s, P, i, e, hs, hs0, hx, hX.mono hsu, hinj.mono hsu,
    fun x ha => hP x (hsu ha), hcov, fun _ ha => hbase (hsu ha),
    fun _ ha => hgraph (hsu ha), hn.mono hsu, hh.mono hsu, fun _ ha => hpos _ (hsu ha),
    fun _ ha => hunit _ (hsu ha), fun _ ha => hi _ (hsu ha),
    fun v => (hframe v).mono hsu, fun v => (he v).mono hsu, hA.mono hsu,
    fun _ ha => hdX _ (hsu ha), fun _ ha => hdn _ (hsu ha), ?_⟩
  intro ε hε hb
  constructor
  · intro U W hU hW
    exact exists_gap_sheet_windows (i := i) (e := e) (A := gapShape n i e) hstat hstat'
      hΩ' hΛ' (hXs.contDiffAt h0u) (hn.contDiffAt h0u) (hh.contDiffAt h0u)
      (hunit _ h0) (hi _ h0) (hdX _ h0) (hdn _ h0)
      ((hu.eventually_mem h0).mono fun _ ha => hbase ha)
      ((hu.eventually_mem h0).mono fun _ ha => hgraph ha) (hpos _ h0)
      (gap_tube_small (hpos _ h0).le hε (hb _ hs0)) (inter_mem hU (hs.mem_nhds hs0))
      (inter_mem hW (hs.mem_nhds hs0))
  · exact gap_sheet_euler (e := e) (i := i) (A := gapShape n i e) hstat hstat' hG hs
      (hXs.mono hsu) (hn.mono hsu) (hh.mono hsu)
      (fun _ ha => hunit _ (hsu ha)) (fun _ ha => hi _ (hsu ha))
      (fun _ ha => hdX _ (hsu ha)) (fun _ ha => hdn _ (hsu ha))
      (fun v => (hframe v).mono hsu) (fun v => (he v).mono hsu) (hA.mono hsu)
      (fun _ ha => hbase (hsu ha)) (fun _ ha => hgraph (hsu ha))
      (fun _ ha => hpos _ (hsu ha)) hε hb
      (fun _ ha => hreg _ (Or.inl (interior_subset (hs' ha).2.1)))
      (fun _ ha => hreg _ (Or.inr (interior_subset (hs' ha).2.2)))
      (fun _ ha => mem_interior_iff_mem_nhds.mp (hs' ha).2.1)
      (fun _ ha => mem_interior_iff_mem_nhds.mp (hs' ha).2.2)

end RemovableSingularityLean.LocalGeometry
