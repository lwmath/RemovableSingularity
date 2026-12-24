/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapEulerPatch
public import RemovableSingularityLean.LocalGeometry.LogGapFamily
public import RemovableSingularityLean.LocalGeometry.LogGapJetContinuity
public import RemovableSingularityLean.LocalGeometry.LogGapNonzero

/-!
# Local variations in a continuous frame

§2. The graph differential is regular and the area vector is
nonzero. Compactness and the continuity of the frame give one time
interval for varying the height on the entire support.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
open MeasureTheory
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {X n : Plane → Space} {s : Set Plane}
  {i : Plane → Plane →ₗᵢ[ℝ] Space} {e : Plane → Plane ≃L[ℝ] Plane}
  {A : Plane → Shape} {h : Plane → ℝ}

variable {G : Space × Space → ℝ} {S T Ω Λ : Set Space}

/-- The window and the support can be fixed before the test is chosen.
The radius of the time interval can depend on that test. -/
theorem exists_gap_regular_patch {x₀ : Plane}
    (hstat : stationary (fun y v => G (y, v)) S Ω)
    (hG : ∀ (y v : Space) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hs : IsOpen s) (hX : ContDiffOn ℝ 1 X s) (hn : ContDiffOn ℝ 1 n s)
    (hh : ContDiffOn ℝ 1 h s)
    (hunit : ∀ x ∈ s, ‖n x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪n x, i x v⟫ = 0)
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hdn : ∀ x ∈ s, HasFDerivAt n ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hframe : ∀ v, ContinuousOn (fun x => i x v) s)
    (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s)
    (hA : ContinuousOn A s)
    (hbase : MapsTo (fun x => X x + h x • n x) s S)
    (hreg : ∀ x ∈ s, ∀ v : Space, v ≠ 0 → ContDiffAt ℝ 1 G (X x + h x • n x, v))
    (hpos : ∀ x ∈ s, 0 ≤ h x)
    (hsmall : ∀ x ∈ s, h x * ‖(Matrix.toEuclideanLin (A x)).toContinuousLinearMap‖ ≤ 1 / 2)
    (hx : x₀ ∈ s) :
    let R := fun x => gapRaise (e x).symm
    let L := gapFrameDensity G X n i A
    let w := gapTestJet R h
    let f := fun x => X x + h x • n x
    ∃ U : Set Plane, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ s ∧
      ∀ (k : Set Plane) (V : Set Space) (ψ : Plane → ℝ),
      IsCompact k → k ⊆ U → IsOpen V → IsCompact (closure V) → closure V ⊆ Ω →
      f '' k ⊆ V → S ∩ V ⊆ f '' U →
      ContDiffOn ℝ 1 ψ s → tsupport ψ ⊆ k →
      IntegrableOn (gapEulerIntegrand R L w ψ) s (gapParamArea X) ∧
        (∫ x in s, gapEulerIntegrand R L w ψ x ∂gapParamArea X) = 0 := by
  intro R L w f
  obtain ⟨U, hu, hxu, hus, H⟩ := exists_gap_euler_patch hstat hG hs hX hn hh hunit hi
    hdX hdn hbase.image_subset hx (hpos _ hx) (hsmall _ hx)
  refine ⟨U, hu, hxu, hus, ?_⟩
  intro k V ψ hk hku hv hvk hvΩ hkv hvu hψ ht
  have hks := hku.trans hus
  have hgood (x) (hx : x ∈ k) : ContDiffAt ℝ 1 G
      (gapJet (X x) (n x) (i x) (gapFrameCofactor (A x)) (A x).trace (A x).det (w x)) := by
    have hxs := hks hx
    have hx' := hs.mem_nhds hxs
    have hq := (gap_jet_nonzero (i := i) (e := e) (A := A) (hX.contDiffAt hx')
      (hn.contDiffAt hx') (hh.contDiffAt hx') (hunit _ hxs) (hi _ hxs)
      (hdX _ hxs) (hdn _ hxs) (hpos _ hxs) (hsmall _ hxs)).2
    exact hreg x hxs _ hq
  obtain ⟨δ, hδ, hd, hc, hder⟩ := exists_gap_family hk (hX.continuousOn.mono hks)
    (hn.continuousOn.mono hks) (fun v => (hframe v).mono hks) (hA.mono hks)
    ((continuousOn_gapTestJet hs he hh).mono hks) ((continuousOn_gapTestJet hs he hψ).mono hks)
    hgood
  refine H k V ψ δ hk hku hv hvk hvΩ hkv hvu hψ ?_ hδ hd hc hder
  intro x hx'
  have hxk : x ∉ tsupport ψ := fun h => hx'.2 (ht h)
  have hz : ψ x = 0 := Function.notMem_support.mp fun h => hxk (subset_tsupport ψ h)
  rw [gapTestJet, hz, fderiv_of_notMem_tsupport ℝ hxk, map_zero]
  rfl

end RemovableSingularityLean.LocalGeometry
