/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayDensity
public import RemovableSingularityLean.IntrinsicFlux.FluxScaledFlowRadial
public import RemovableSingularityLean.IntrinsicFlux.FluxFanNormal
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnFubini
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-!
# Radial data on a compact rectangle containing a stopped cell

§5. The rectangle stays away from the pole and within
the flow strip. Ellipticity, the angular Jacobi equation and regularity
of the pulled-back normal hold up to both radial endpoints.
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
local notation "D" => fderiv ℝ

theorem flux_ray_rectangle {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {F : E3 → E3 → ℝ} {m L : ℝ}
    (hflow : ∀ {B : Q → E3 × E3} {I : Set ℝ} {t θ : ℝ},
      MassFlowOn S B I → IsOpen I → t ∈ I → (B (t,θ)).1 ∈ closedBall (0 : E3) (1/2) →
      let a := fun q => fluxRadialA F S (B q).1 (B q).2
      m ≤ a (t,θ) ∧ a (t,θ) ≤ L ∧ ContDiffAt ℝ 1 a (t,θ)) :
    let l := k * cappedRadius S d p / 20
    let τ := fluxClosedStop (T p)
    let X := fun z => (A p z).1
    let N := ν ∘ X
    let a := fun q => fluxRadialA F S (A p q).1 (A p q).2
    0 < l ∧ ∃ b : ℝ, b ∈ Ioo l (2*d) ∧ MapsTo τ (Icc (-π) π) (Ioo l b) ∧
      let J := Icc l b ×ˢ Icc (-π) π
      (∃ R, LipschitzOnWith R (f ∘ X) J) ∧
      ∀ q ∈ J, let j := fun r => fluxPolarDensity (A p) (r,q.2)
        ContDiffAt ℝ 1 (A p) q ∧ ContDiffAt ℝ 1 N q ∧ m ≤ a q ∧ a q ≤ L ∧
        ContDiffAt ℝ 1 a q ∧ ContDiffAt ℝ 1 j q.1 ∧ 0 < j q.1 ∧
        fluxPolarError (A p) l q = deriv j q.1 / j q.1 - 1 / (l+q.1) := by
  intro l τ X N a
  obtain ⟨_,_,hc,ht⟩ := flux_turn_continuous hs hproper ho hd hk hsel hp
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨u,v,δ,hδ,hu,hv,huv,hA,h0,_⟩ := (hfan p hp).1
  have hh : ‖p‖ < 1 / 4 := mem_ball_zero_iff.mp (hK (hPK hp.1).2)
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num)
  have hπ := (neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos
  obtain ⟨φ,hφ,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hπ.le) hc
  obtain ⟨b,hb,hb'⟩ := exists_between (ht φ hφ).1.2
  have hm : MapsTo τ (Icc (-π) π) (Ioo l b) := by
    intro θ hθ
    refine ⟨?_,lt_of_le_of_lt (hmax hθ) hb⟩
    have hu : 2*l ≤ τ θ := (ht θ hθ).1.1
    linarith only [hu,hl]
  have hlb := (hm hφ).1.trans (hm hφ).2
  let J := Icc l b ×ˢ Icc (-π) π
  have hi {t} (h : t ∈ Icc l b) : t ∈ Ioo 0 (2*d) :=
    ⟨hl.trans_le h.1,h.2.trans_lt hb'⟩
  have hn (z) (hz : z ∈ J) := flux_fan_normal (q := z) hs hν hδ hd' hh hA
    (fun θ => congrArg Prod.fst (h0 θ)) (hi hz.1)
  have hreg (z) (hz : z ∈ J) : ContDiffAt ℝ 1 (A p) z :=
    (hA z.1 ⟨(neg_lt_zero.mpr hδ).trans (hi hz.1).1,(hi hz.1).2⟩ z.2).2
  refine ⟨hl,b,⟨hlb,hb'⟩,hm,?_,?_⟩
  · have hJ : IsCompact J := isCompact_Icc.prod isCompact_Icc
    have hr : LocallyLipschitzOn J X := by
      intro q hq
      obtain ⟨R,W,hW,hR⟩ := (hreg q hq).fst.exists_lipschitzOnWith
      exact ⟨R,W,mem_nhdsWithin_of_mem_nhds hW,hR⟩
    obtain ⟨R,hR⟩ := hr.exists_lipschitzOnWith_of_compact hJ
    have hx : X '' J ⊆ S := image_subset_iff.mpr fun q hq => (hn q hq).1.1
    obtain ⟨C,hC⟩ := (hf.mono hx).exists_lipschitzOnWith_of_compact
      (hJ.image_of_continuousOn hR.continuousOn)
    exact ⟨_,hC.comp hR (mapsTo_image X _)⟩
  intro q hq j
  have ht' := hi hq.1
  obtain ⟨ha,hb,hc⟩ := hflow hA isOpen_Ioo
    ⟨(neg_lt_zero.mpr hδ).trans ht'.1,ht'.2⟩ (hn q hq).1.2
  obtain ⟨hj,hpos,he⟩ := flux_ray_density hs hproper ho hh hδ hd hd' hG hsmall hA h0
    hu hv huv hGauss q.2 q.1 ht'
  exact ⟨hreg q hq,(hn q hq).2,ha,hb,hc,hj,hpos,he l⟩
end RemovableSingularityLean.IntrinsicFlux
