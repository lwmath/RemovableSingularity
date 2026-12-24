/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxGeodesic
public import RemovableSingularityLean.OneSidedCurvature.MassFlowFan
import Mathlib.Tactic.Linarith

/-!
# A common geodesic fan for the shifted cells

§5. Build the angular family once per center, independently
of the endpoint. The unweighted fan for a singleton covers the entire
intrinsic ball. Only the shifted minimum determines which rays to keep.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open scoped Real RealInnerProductSpace
local notation "Q" => ℝ × ℝ

theorem flux_fan {S P U K : Set E3} {p : E3} {d k : ℝ}
    (hs : embedded_surface S) (hprop : proper_in S U) (ho : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hm : ∀ w ∈ S, D S p w < E (2*d) → w ∈ K)
    (hd : 0 < d) (hk : 0 < k) (hps : p ∈ S) (hp : p ∈ P) :
    ∃ (a b : E3) (δ : ℝ) (F : Q → E3 × E3), 0 < δ ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 ∧
      MassFlowOn S F (Ioo (-δ) (2*d)) ∧ (∀ θ, F (0,θ) = (p,rayDirection a b θ)) ∧
      (∀ θ, fderiv ℝ F (0,θ) (0,1) = (0,rayTransverse a b θ)) ∧
      InjOn (rayDirection a b) (Ioc (-π) π) ∧
      ∀ x, x ≠ p → fluxEnvelope S P d k x = fluxCost S d k p x →
        fluxEnvelope S P d k x < ⊤ → fluxRadius S P d k x < 2*d →
        ∃ T ∈ Ioo 0 (2*d), ∃ θ ∈ Ioc (-π) π, (F (T,θ)).1 = x ∧ D S p x = E T ∧
          ∀ t ∈ Icc 0 T, D S p (F (t,θ)).1 = E t ∧
            fluxRadius S P d k (F (t,θ)).1 = k * R S d p / 20 + t ∧
            fluxEnvelope S P d k (F (t,θ)).1 = fluxCost S d k p (F (t,θ)).1 := by
  let rank := fun _ : E3 => (0 : ℕ)
  have hc : ∀ w ∈ ({p} : Set E3), massCell S {p} rank d w ⊆ S ∩ K := by
    rintro w hw y hy
    obtain rfl := mem_singleton_iff.mp hw
    exact ⟨hy.1,hm y hy.1 hy.2.1⟩
  obtain ⟨a,b,δ,F,hδ,ha,hb,hab,hF,h0,hder,hinj,hreach⟩ :=
    mass_cell_fan hs hprop ho hK hKU (finite_singleton p) (mem_singleton p) hps hc hd
  refine ⟨a,b,δ,F,hδ,ha,hb,hab,hF,h0,hder,hinj,?_⟩
  intro x hx h hf hr
  have he : E (fluxRadius S P d k x) = fluxEnvelope S P d k x :=
    ENNReal.ofReal_toReal hf.ne
  have hb' : D S p x < E (2*d) := by
    have hu := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2*d)).mpr hr
    rw [he,h] at hu
    exact lt_of_le_of_lt (le_add_of_nonneg_left bot_le) hu
  obtain ⟨T,γ,ht,ht',he',hγ,hT,hmap,hl,hi,_,hmin⟩ :=
    flux_geodesic hs hprop ho hK hKU hm hd hk hps hp h hb'
  have ht0 : 0 < T := lt_of_le_of_ne ht (fun h => hx (hT.symm.trans ((congrArg γ h.symm).trans hγ)))
  have htD (t) (htime : t ∈ Icc 0 T) : D S p (γ t) = E t := by
    simpa only [hγ,sub_zero] using hi 0 t le_rfl htime.1 htime.2
  have hcell : MapsTo γ (Icc 0 T) (massCell S {p} rank d p) := by
    intro t ht
    refine ⟨(hmap ht).1,(htD t ht).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).mpr (ht.2.trans_lt ht')),?_⟩
    intro w hw
    rw [mem_singleton_iff.mp hw]
    exact Or.inr ⟨le_rfl,le_rfl⟩
  obtain ⟨θ,hθ,hmatch⟩ := hreach T ⟨ht0,ht'⟩ γ hγ hcell hl (by rwa [hT])
  refine ⟨T,⟨ht0,ht'⟩,θ,hθ,(hmatch T (right_mem_Icc.mpr ht)).symm.trans hT,he',?_⟩
  intro t ht
  rw [← hmatch t ht]
  exact ⟨htD t ht,(hmin t ht).1,(hmin t ht).2.1⟩

end RemovableSingularityLean.IntrinsicFlux
