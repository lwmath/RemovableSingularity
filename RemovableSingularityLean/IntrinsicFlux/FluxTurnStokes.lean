/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarStokes
public import RemovableSingularityLean.IntrinsicFlux.FluxFanNormal
public import RemovableSingularityLean.IntrinsicFlux.FluxWeightedForm
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
import Mathlib.Tactic.Linarith

/-!
# Stokes for the weighted form on each selected polar cell

§5. Work up to the actual first tie.
Compactness gives a larger rectangle in the positive flow strip.
The periodic traces of position and velocity identify the two
radial sides, leaving only the tie and core boundaries.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

open Metric RemovalCriteria LocalGeometry OneSidedCurvature
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "R" => cappedRadius

theorem flux_turn_stokes {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f) {B : Data → Cov} (hB : ContDiff ℝ ∞ B) :
    let l := k * R S d p / 20
    let τ := fluxClosedStop (T p)
    let X := fun z => (A p z).1
    let N := ν ∘ X
    let e := fun z => fluxOrientedFrame (N z) (A p z).2
    let H₀ := fun z => B ((X z,N z),e z)
    let W := fun z => f (X z) ^ 2 • H₀ z
    let D := fun θ => ∫ t in l..τ θ, fluxSliceWedge W N t θ
    let G := fluxTraceDifference W N l τ
    (∃ b : ℝ, b ∈ Ioo l (2*d) ∧ MapsTo τ (Icc (-π) π) (Ioo l b) ∧
      let J := Icc l b ×ˢ Icc (-π) π
      (∀ z ∈ J, ContDiffAt ℝ 1 H₀ z ∧ ContDiffAt ℝ 1 N z) ∧
        ∃ L, LipschitzOnWith L W J ∧ LipschitzOnWith L N J) ∧
    IntervalIntegrable D volume (-π) π ∧ IntervalIntegrable G volume (-π) π ∧
      (∫ θ in -π..π, D θ) = ∫ θ in -π..π, G θ := by
  intro l τ X N e H₀ W D G
  obtain ⟨_,hper,hc,ht⟩ := flux_turn_continuous hs hproper ho hd hk hsel hp
  obtain ⟨⟨K',hτ⟩,_,_,he,_⟩ := flux_turn_lipschitz hs hproper ho hd hk hsel hp
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨u,v,δ,hδ,_,_,_,hA,h0,_⟩ := (hfan p hp).1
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
  obtain ⟨hH,L,hW,hN⟩ := flux_weighted_form (I := J) (ν := ν) (isCompact_Icc.prod isCompact_Icc)
    hreg (fun z hz => (hn z hz).1.1) (fun z hz => (hn z hz).2) hf hB
  refine ⟨⟨b,⟨hlb,hb'⟩,hm,fun z hz => ⟨hH z hz,(hn z hz).2⟩,L,hW,hN⟩,?_⟩
  refine flux_polar_stokes (P := W) (N := N) (T := τ) hlb.le hπ.le hW hN
    (fun z hz => (hn z hz).2) hτ hm he ?_
  intro t ht
  have hs' : A p (t,-π) = A p (t,π) := by
    simpa only [two_mul,neg_add_cancel_left] using (hper _ (hi ht) (-π)).symm
  simp only [W,H₀,e,N,Function.comp_apply,X,hs',and_self]

end RemovableSingularityLean.IntrinsicFlux
