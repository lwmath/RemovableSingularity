/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRetained
import RemovableSingularityLean.IntrinsicFlux.FluxLevelChart
import RemovableSingularityLean.IntrinsicFlux.FluxTurnFubini
import RemovableSingularityLean.IntrinsicFlux.FluxSlice
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Measurability of the retained points

§5. The test for retaining a parameter is membership
of the doubled radial parameter in the same minimizing cell.
Before the cut the polar map is a Borel embedding.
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

theorem flux_retained_measurable {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G) :
    MeasurableSet (fluxRetained S P V d k A T) := by
  let Z := fluxContributing S P V d k
  let I := fun p : Z => fluxParams S P d k p (A p)
  let X := fun (p : Z) q => (A p q).1
  let J := fun p : Z => {q ∈ I p | q.1 ≤ T p q.2 / 2}
  have hZ : Z.Finite := hsel.1.subset fun _ h => h.1
  let _ := hZ.fintype
  have he : fluxEarly S P V d k A T = ⋃ p : Z, X p '' J p := by
    ext x
    constructor
    · rintro ⟨p,hp,q,hq,ht,rfl⟩
      exact mem_iUnion.mpr ⟨⟨p,hp⟩,q,⟨hq,ht⟩,rfl⟩
    intro h
    obtain ⟨p,q,⟨hq,ht⟩,rfl⟩ := mem_iUnion.mp h
    exact ⟨p,p.property,q,hq,ht,rfl⟩
  rw [fluxRetained,he]
  refine (MeasurableSet.iUnion fun p => ?_).inter (measurableSet_fluxOmega hs hsel.1)
  have hm := (flux_turn_fubini hs hproper ho hd hk hsel p.property).1
  obtain ⟨_,_,hc,_⟩ := flux_level_slice hs hd hk hsel p.property
  have hi := (flux_level_patch hs hproper ho hd hd' hk hK hsel hG hsmall hGauss p.property).1
  let l := k * cappedRadius S d p / 20
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd
    (hsel.2.1 p.property.1).1)) (by norm_num)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  have hslice := (hfan p p.property).2.2.2.2
  have hsub : J p ⊆ massBeforeCut (I p) := by
    intro q hq
    obtain ⟨hT,ht,_⟩ := hslice q.2 hq.1.1.2
    have hh : q.1 ∈ Ioo l (T p q.2) := ⟨hq.1.1.1.1,
      by linarith only [hq.2,hl,show 2*l ≤ T p q.2 from hT.1]⟩
    rw [← (flux_params_slice hq.1.1.2 hT.2 hl ht).2] at hh
    exact hh
  have hJ : MeasurableSet (J p) := by
    let g : Q → Q := fun q => (2*q.1,q.2)
    have hg : Measurable g := (measurable_const.mul measurable_fst).prodMk measurable_snd
    suffices J p = I p ∩ g ⁻¹' I p by rw [this]; exact hm.inter (hm.preimage hg)
    ext q
    refine and_congr_right fun hq => ?_
    obtain ⟨hT,ht,_⟩ := hslice q.2 hq.1.2
    have hh : l < q.1 := hq.1.1.1
    change q.1 ≤ T p q.2 / 2 ↔ 2*q.1 ∈ {r | (r,q.2) ∈ fluxParams S P d k p (A p)}
    rw [(flux_params_slice hq.1.2 hT.2 hl ht).1,mem_Ioc]
    constructor
    · intro h
      exact ⟨show l < 2*q.1 by linarith only [hl,hh],by linarith only [h]⟩
    intro h
    linarith only [h.2]
  exact hJ.image_of_continuousOn_injOn (hc.mono hsub) (hi.mono hsub)

end RemovableSingularityLean.IntrinsicFlux
