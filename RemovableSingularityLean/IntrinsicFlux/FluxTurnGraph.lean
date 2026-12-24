/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSheetEstimate
import RemovableSingularityLean.IntrinsicFlux.FluxSheetZero
import RemovableSingularityLean.IntrinsicFlux.FluxPatchNorms
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Topology.Connected.Clopen

/-!
# The return graph on the union of starting balls

§5. The zero locus is clopen in
the relative domain, so logarithmic derivatives can be taken on
exactly the noncoincident components. All base quantities in the
smallness condition are evaluated on that domain.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => intrinsicEDist


variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {Y : Set E3} {ν : E3 → E3} {F : ℝ → E3 → E3 → Prop} {D₁ : E3 → ℝ≥0∞}
    {δ c b : ℝ}

theorem flux_turn_graph (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc (0:ℝ) (1/8)) (hsmall : 3*b ≤ δ)
    (hc : 3*b ≤ c) :
    let s := fluxRadius S P d k
    let U := fluxTurnDomain S Y s b
    ∃ f : E3 → ℝ, FluxSheetHeight S Y ν s F b f ∧
      let w := fun z => f z • ν z
      let h := fun z => ‖w z‖
      Y ⊆ U ∧ U ⊆ S ∧ (∀ p ∈ U, U ∈ 𝓝[S] p) ∧ ContDiffOn ℝ 1 w U ∧
      (∀ p ∈ U, ∃ g : E3 → ℝ, defines_surface_at 2 g U p ∧
        ∀ v, fderiv ℝ g p v = 0 → ⟪w p,v⟫ = 0) ∧
      (∀ x : U, (∀ y ∈ connectedComponent x, h y = 0) ∨ ∀ y ∈ connectedComponent x, 0 < h y) ∧
      (∀ p ∈ U, p ∈ closedBall (0:E3) (1/2) ∧ p + w p ∈ S ∩ closedBall (0:E3) (1/2)) ∧
      (∀ p ∈ U, 0 < s p ∧ h p / s p + ‖gapBaseGradient U h p‖ ≤ 626*δ ∧
        h p * (1 + gapBaseCurvature U p) + ‖gapBaseGradient U h p‖ ≤ 842*δ) := by
  intro s U
  obtain ⟨f,hf⟩ := flux_sheet_height hs hsel hK hν hY hδ hb hsmall hc
  refine ⟨f,hf,?_⟩
  intro w h
  have hu : U ⊆ S := fun _ hp => hp.1
  have ho : ∀ p ∈ U, U ∈ 𝓝[S] p := fun _ hp => flux_turn_domain_open hs hp
  have hest := fun p (hp : p ∈ U) =>
    flux_sheet_estimate hs hsel hK hν hY hδ hb hsmall hc hf hp
  have hw : ContDiffOn ℝ 1 w U := fun p hp => (hest p hp).1.mono hu
  have hmem : ∀ p ∈ U, p ∈ S ∩ closedBall (0:E3) (1/2) ∧
      p + w p ∈ S ∩ closedBall (0:E3) (1/2) ∧ ‖ν p‖ = 1 := by
    rintro p ⟨hp,x,hx,hd⟩
    obtain ⟨h₁,h₂,h₃,_⟩ := flux_sheet_normals hs hsel hK hν hY hδ hb hsmall hf hx hp hd
    exact ⟨h₁,h₂,h₃⟩
  refine ⟨flux_turn_domain_mem hY hb.1,hu,ho,hw,?_,?_,
    fun p hp => ⟨(hmem p hp).1.2,(hmem p hp).2.1⟩,?_⟩
  · intro p hp
    obtain ⟨hv,hn⟩ := hν p (hmem p hp).1
    obtain ⟨g,hg,he⟩ := flux_normal_chart hs (hu hp) hv hn
    have hu' : U =ᶠ[𝓝 p] S := by
      filter_upwards [mem_nhdsWithin_iff_eventually.mp (ho p hp)] with z hz
      exact ⟨fun h => hu h,hz⟩
    refine ⟨g,hg.congr hu'.symm,fun v hv' => ?_⟩
    change ⟪f p • ν p,v⟫ = 0
    rw [real_inner_smul_left,he.self_of_nhdsWithin (hu hp),
      ((gap_local_normal_eventually hg).self_of_nhds.2.2.2 v).mp hv',mul_zero]
  · let Z := {x : U | h x = 0}
    have hcont : Continuous (fun x : U => h x) :=
      continuousOn_iff_continuous_domRestrict.mp hw.continuousOn.norm
    have hz : IsClopen Z := by
      refine ⟨isClosed_eq hcont (continuous_const (y := (0:ℝ))),isOpen_iff_mem_nhds.mpr ?_⟩
      intro p hp
      change ‖f p • ν p‖ = 0 at hp
      have hf0 : f p = 0 := by simpa [norm_smul,(hmem p p.property).2.2] using hp
      have ht : Tendsto (fun z : U => (z:E3)) (𝓝 p) (𝓝[S] p) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
          Eventually.of_forall fun z => hu z.property⟩
      filter_upwards [ht.eventually
        (flux_sheet_zero hs hsel hK hν hY hδ hb hsmall hc hf p.property hf0)] with z hz
      change f z = 0 at hz
      show ‖f z • ν z‖ = 0
      rw [hz,zero_smul,norm_zero]
    intro x
    by_cases hx : x ∈ Z
    · exact Or.inl fun _ hy => hz.connectedComponent_subset hx hy
    · exact Or.inr fun y hy => lt_of_le_of_ne (norm_nonneg _)
        (Ne.symm (show h y ≠ 0 from hz.compl.connectedComponent_subset hx hy))
  · intro p hp
    obtain ⟨h₁,h₂⟩ := flux_patch_norms hs hp hu ho
    rw [h₁,h₂ h]
    exact (hest p hp).2.2

end RemovableSingularityLean.IntrinsicFlux
