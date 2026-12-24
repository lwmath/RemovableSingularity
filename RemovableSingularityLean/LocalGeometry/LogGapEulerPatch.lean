/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapDeformedArea
public import RemovableSingularityLean.LocalGeometry.LogGapEndpoint
public import RemovableSingularityLean.LocalGeometry.LogGapTube
public import RemovableSingularityLean.LocalGeometry.LogGapCoordinates
import Mathlib.Tactic.Positivity

/-!
# Local Euler equation with the induced base measure

For §2 the patch is chosen before the test and the time interval.
The stationary flow supplies the energy witnesses. The formula for the
moving energy and finiteness of the base area follow from the geometric
calculation above.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {X n : Plane → Space} {h : Plane → ℝ} {s : Set Plane}
  {S Ω : Set Space}
  {G : Space × Space → ℝ} {i : Plane → Plane →ₗᵢ[ℝ] Space}
  {e : Plane → Plane ≃L[ℝ] Plane} {A : Plane → Shape}

/-- Smallness at the center fixes a base neighborhood usable for every
height test there. An isolating window and compact regularity of the
density and its first variation are explicit inputs to differentiation. -/
theorem exists_gap_euler_patch {x₀ : Plane}
    (hstat : stationary (fun y v => G (y, v)) S Ω)
    (hG : ∀ (y v : Space) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hs : IsOpen s) (hX : ContDiffOn ℝ 1 X s) (hn : ContDiffOn ℝ 1 n s)
    (hh : ContDiffOn ℝ 1 h s)
    (hunit : ∀ x ∈ s, ‖n x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪n x, i x v⟫ = 0)
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hdn : ∀ x ∈ s, HasFDerivAt n ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hbase : (fun x => X x + h x • n x) '' s ⊆ S)
    (hx : x₀ ∈ s) (hz : 0 ≤ h x₀)
    (hsmall : h x₀ * ‖(Matrix.toEuclideanLin (A x₀)).toContinuousLinearMap‖ ≤ 1 / 2) :
    let R := fun x => gapRaise (e x).symm
    let L := gapFrameDensity G X n i A
    let w := gapTestJet R h
    let f := fun x => X x + h x • n x
    ∃ U : Set Plane, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ s ∧
      ∀ (k : Set Plane) (V : Set Space) (ψ : Plane → ℝ) (δ : ℝ),
      IsCompact k → k ⊆ U → IsOpen V → IsCompact (closure V) → closure V ⊆ Ω →
      f '' k ⊆ V → S ∩ V ⊆ f '' U →
      ContDiffOn ℝ 1 ψ s → (∀ x ∈ s \ k, gapTestJet R ψ x = 0) →
      0 < δ → (∀ x ∈ k, ∀ t ∈ Icc (-δ) δ,
        DifferentiableAt ℝ (L x) (w x + t • gapTestJet R ψ x)) →
      (∀ t ∈ Icc (-δ) δ, ContinuousOn (fun x => L x (w x + t • gapTestJet R ψ x)) k) →
      ContinuousOn (fun p : ℝ × Plane =>
        fderiv ℝ (L p.2) (w p.2 + p.1 • gapTestJet R ψ p.2) (gapTestJet R ψ p.2))
        (Icc (-δ) δ ×ˢ k) →
      IntegrableOn (gapEulerIntegrand R L w ψ) s (gapParamArea X) ∧
        (∫ x in s, gapEulerIntegrand R L w ψ x ∂gapParamArea X) = 0 := by
  intro R L w f
  have hx' := hs.mem_nhds hx
  have hd : Module.finrank ℝ (Plane × ℝ) = Module.finrank ℝ Space := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      finrank_euclideanSpace_fin]
  obtain ⟨D, hD⟩ :=
    exists_gap_coordinate_deriv hd (hunit _ hx) (hi _ hx) (hdX _ hx) (hdn _ hx) hz hsmall
  obtain ⟨O, r, ho, hxo, hos, hr, hfield⟩ := exists_gap_local_field hs hx
    isOpen_univ (mem_univ _) (hX.contDiffAt hx') (hn.contDiffAt hx') (hh.continuousOn.continuousAt hx') hD
  obtain ⟨P, hp, hxP, hinj, hreg⟩ := exists_gap_tube_domain (hX.contDiffAt hx')
    (hn.contDiffAt hx') (hunit _ hx) (hi _ hx) (hdX _ hx) (hdn _ hx) hz hsmall
  have hc : ContinuousAt (fun x => (x, h x)) x₀ :=
    continuousAt_id.prodMk (hh.continuousOn.continuousAt hx')
  obtain ⟨U, hU, hu, hxU⟩ := mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hxo) (hc.preimage_mem_nhds (hp.mem_nhds hxP)))
  have hus : U ⊆ s := (hU.trans inter_subset_left).trans hos
  refine ⟨U, hu, hxU, hus, ?_⟩
  intro k V ψ δ hk hku hv hvk hvΩ hkv hvu hψ hjet hδ hdiff hval hder
  have hks := hku.trans hus
  have hkv' : f '' k ⊆ S ∩ V := subset_inter ((image_mono hks).trans hbase) hkv
  have hsu (x : Plane) (hx : x ∈ U \ k) : ψ x = 0 :=
    congrArg Prod.fst (hjet x ⟨hus hx.1, hx.2⟩)
  have hc' : ContinuousOn f s := hX.continuousOn.add (hh.continuousOn.smul hn.continuousOn)
  obtain ⟨Y, hY, -, -, hext⟩ := hfield ψ hψ
  have hμ := gapParamArea_lt_top hk (fun x hx => hX.contDiffAt (hs.mem_nhds (hks hx)))
  refine gapEulerIntegrand_of_patch hstat hv hvk hvΩ hku (hψ.continuousOn.mono hks) hsu
    (fun x hx => hunit x (hks hx)) (hc'.mono hks) hkv' hvu hY hr
    (fun x hx => hext x (hU hx).1) hs hk hks hμ.ne hjet hδ hdiff hval hder ?_
  obtain ⟨a, ha⟩ := variation_test.exists_has_energy hstat hv hvk hvΩ
  exact gap_deformed_area ha hG hk hku hu hv hkv' ((image_mono hus).trans hbase) hvu
    hp hinj (fun _ hx => (hU hx).2) hreg (hX.mono hus) (hn.mono hus) (hh.mono hus)
    (hψ.mono hus) hsu (fun x hx => hunit x (hks hx)) (fun x hx => hi x (hks hx))
    (fun x hx => hdX x (hks hx)) (fun x hx => hdn x (hks hx))

end RemovableSingularityLean.LocalGeometry
