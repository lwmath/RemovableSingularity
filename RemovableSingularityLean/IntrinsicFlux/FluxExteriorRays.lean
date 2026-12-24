/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxImageNull
import RemovableSingularityLean.IntrinsicFlux.FluxSlice
import RemovableSingularityLean.IntrinsicFlux.FluxMomentsCover
import Mathlib.Tactic.NormNum

/-!
# Strict rays almost everywhere in the buffered exterior

§5. The finite family of polar image null sets
discards all terminal points at once. The statement does not
require prior measurability of a corrected gradient.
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

theorem flux_exterior_rays {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T) :
    ∀ᵐ x ∂(surfaceMeasure E3).restrict (fluxOmega S P d k),
      closedBall x (13/4*d) ⊆ V →
      ∃ p ∈ fluxContributing S P V d k, ∃ θ ∈ Ioc (-π) π,
        ∃ t ∈ Ioo (k * cappedRadius S d p / 20) (T p θ), (A p (t,θ)).1 = x := by
  obtain ⟨hP,hPK,_,_,_,_,hb,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  let Z := fluxContributing S P V d k
  let I := fun p => fluxParams S P d k p (A p)
  let X := fun p q => (A p q).1
  have hz : Z.Finite := hP.subset fun _ h => h.1
  let _ : Countable Z := hz.countable.to_subtype
  have hPS : P ⊆ S := hPK.trans inter_subset_left
  have hnull (p : Z) : X p '' I p =ᵐ[surfaceMeasure E3] X p '' massBeforeCut (I p) := by
    obtain ⟨_,_,δ,hδ,_,_,_,hA,h0,_⟩ := (hfan p p.property).1
    exact (flux_image_null hs hPS p.property.1 hd hk hδ hA
      (fun θ => congrArg Prod.fst (h0 θ))).2.2.2
  filter_upwards [ae_restrict_mem (measurableSet_fluxOmega hs hP),
    ae_restrict_of_ae (ae_all_iff.mpr hnull)] with x hx h hbuf
  have hc := flux_cover (A := A) hP hd hk (fun y h => ⟨(hb y h).1,(hb y h).2.2.2.2⟩)
    (fun p hp => (hfan p hp).2.1) hx hbuf
  obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp hc
  have hcut : x ∈ X p '' massBeforeCut (I p) := (h ⟨p,hp⟩).mp hx'
  obtain ⟨⟨t,θ⟩,ht,hx''⟩ := hcut
  have hθ : θ ∈ Ioc (-π) π := ht.1.1.2
  obtain ⟨hT,hrad,_⟩ := (hfan p hp).2.2.2.2 θ hθ
  have hl : 0 < k * cappedRadius S d p / 20 :=
    div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp.1))) (by norm_num)
  refine ⟨p,hp,θ,hθ,t,?_,hx''⟩
  rw [← (flux_params_slice (A := A p) (P := P) (p := p) (k := k) hθ hT.2 hl hrad).2]
  exact ht
end RemovableSingularityLean.IntrinsicFlux
