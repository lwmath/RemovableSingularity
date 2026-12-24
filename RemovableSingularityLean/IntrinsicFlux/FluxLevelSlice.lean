/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxSlice
import Mathlib.Tactic.Linarith

/-!
# Angular sections strictly before the first tie

§5. At level r the time in the fan is r minus
its own offset. Cutting out its closed core and the terminal graph
leaves exactly the indicated angular subset.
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

/-- Angles belonging to the open cell on the level of the shifted radius. -/
@[expose] def fluxLevelAngles (l r : ℝ) (T : ℝ → ℝ) : Set ℝ :=
  {θ ∈ Ioc (-π) π | 2*l < r ∧ r < l + T θ}

theorem flux_level_slice {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k) :
    let l := k * cappedRadius S d p / 20
    let s := fluxRadius S P d k
    let I := fluxParams S P d k p (A p)
    let J := massBeforeCut I
    let X := fun q => (A p q).1
    MeasurableSet J ∧ I =ᵐ[volume] J ∧ ContinuousOn X J ∧
    ∀ r : ℝ, let L := fluxLevelAngles l r (T p)
      {θ | (r-l,θ) ∈ J} = L ∧ MeasurableSet L ∧
      ∀ θ ∈ L, let q := (r-l,θ)
        r-l ∈ Ioo 0 (2*d) ∧ s (X q) = r ∧ X q ∈ fluxOmega S P d k ∧
        X q ∉ fluxInterface S s ∧ fluxIncoming S s (X q) = {(A p q).2} := by
  intro l s I J X
  obtain ⟨_,hPK,_,hsep,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨⟨a,b,δ,hδ,_,_,_,hA,h0,_⟩,_,_,_,hstop⟩ := hfan p hp
  have h0' (θ) : (A p (0,θ)).1 = p := congrArg Prod.fst (h0 θ)
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num)
  have hI : IsSigmaCompact I := flux_params_sigma hs hp.1 hk hδ hA h0'
  have hm : MeasurableSet J := by
    obtain ⟨B,hB,he⟩ := (mass_before_cut hI).1
    unfold J
    exact he ▸ MeasurableSet.iUnion fun n => (hB n).measurableSet
  have hc : I =ᵐ[volume] J := by
    refine ae_eq_set.mpr ⟨(mass_before_cut hI).2,?_⟩
    rw [sdiff_eq_empty.mpr (show J ⊆ I from fun _ h => h.1),measure_empty]
  have ht (q) (hq : q ∈ J) : q.1 ∈ Ioo 0 (2*d) := ⟨hl.trans hq.1.1.1.1,hq.1.1.1.2⟩
  refine ⟨hm,hc,?_,?_⟩
  · intro q hq
    have hu := ht q hq
    exact (hA q.1 ⟨(neg_lt_zero.mpr hδ).trans hu.1,hu.2⟩ q.2).2.fst.continuousAt.continuousWithinAt
  intro r L
  have he : {θ | (r-l,θ) ∈ J} = L := by
    ext θ
    by_cases hθ : θ ∈ Ioc (-π) π
    · obtain ⟨hT,hs',_⟩ := hstop θ hθ
      have hh := Set.ext_iff.mp (flux_params_slice hθ hT.2 hl hs').2 (r-l)
      change (r-l,θ) ∈ J ↔ θ ∈ Ioc (-π) π ∧ 2*l < r ∧ r < l + T p θ
      refine hh.trans ?_
      change r-l ∈ Ioo l (T p θ) ↔ _
      simp only [mem_Ioo,hθ,true_and]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
    exact iff_of_false (fun h => hθ h.1.1.2) (fun h => hθ h.1)
  refine ⟨he,he ▸ hm.preimage (measurable_const.prodMk measurable_id),?_⟩
  intro θ hθ q
  have hq : q ∈ J := (Set.ext_iff.mp he θ).mpr hθ
  have hi := ht q hq
  have hx := flux_image_exterior hs (hPK.trans inter_subset_left) hp.1 hd hk hsep hδ hA h0'
  have hsr : s (X q) = r := hq.1.2.trans (add_sub_cancel _ _)
  refine ⟨hi,hsr,hx ⟨q,hq.1,rfl⟩,?_⟩
  exact (hstop θ hθ.1).2.2.2.1 (r-l) ⟨hi.1,by linarith only [hθ.2.2]⟩

end RemovableSingularityLean.IntrinsicFlux
