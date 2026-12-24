/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCellFubini
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
public import RemovableSingularityLean.IntrinsicFlux.FluxSlice

/-!
# Fubini's theorem for a selected cell

§5. Each half-open radial section ends
at the first tie. The closed stopping time agrees with the original
one on the half-open angular interval.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real

local notation "Q" => ℝ × ℝ

theorem flux_turn_fubini {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k) :
    let l := k * cappedRadius S d p / 20
    let τ := fluxClosedStop (T p)
    let I := fluxParams S P d k p (A p)
    MeasurableSet I ∧ (∀ b : ℝ, MapsTo τ (Icc (-π) π) (Ioo l b) → I ⊆ Icc l b ×ˢ Icc (-π) π) ∧
      ∀ W : Q → ℝ, IntegrableOn W I →
        (∫ q in I, W q) = ∫ θ in -π..π, ∫ t in l..τ θ, W (t,θ) := by
  intro l τ I
  obtain ⟨_,_,he,_⟩ := flux_turn_lipschitz hs hproper ho hd hk hsel hp
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨⟨u,v,δ,hδ,_,_,_,hA,h0,_⟩,_,_,_,hstop⟩ := hfan p hp
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num)
  have hm : MeasurableSet I := by
    obtain ⟨C,hC,hcov⟩ := flux_params_sigma hs hp.1 hk hδ hA (fun θ => congrArg Prod.fst (h0 θ))
    unfold I
    rw [← hcov]
    exact MeasurableSet.iUnion fun n => (hC n).measurableSet
  have hθ (q) (hq : q ∈ I) : q.2 ∈ Ioc (-π) π := hq.1.2
  have hsec (θ) (h : θ ∈ Ioc (-π) π) : l ≤ τ θ ∧ {t | (t,θ) ∈ I} = Ioc l (τ θ) := by
    rw [show τ θ = T p θ from he h]
    obtain ⟨ht,hslice,_⟩ := hstop θ h
    exact ⟨(le_mul_of_one_le_left hl.le one_le_two).trans ht.1,
      (flux_params_slice h ht.2 hl hslice).1⟩
  refine ⟨hm, ?_, fun _ hi => flux_cell_fubini hm (neg_le_self Real.pi_pos.le) hθ hsec hi⟩
  intro b hb q hq
  have ha := Ioc_subset_Icc_self (hθ q hq)
  have ht : q.1 ∈ Ioc l (τ q.2) := by
    rw [← (hsec q.2 (hθ q hq)).2]
    exact hq
  exact ⟨⟨ht.1.le,ht.2.trans (hb ha).2.le⟩,ha⟩

end RemovableSingularityLean.IntrinsicFlux
