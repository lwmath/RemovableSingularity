/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxEndpointInj
import RemovableSingularityLean.IntrinsicFlux.FluxTerminal
import RemovableSingularityLean.IntrinsicFlux.FluxCover
import RemovableSingularityLean.IntrinsicFlux.FluxCoreBranch
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of the labels before the terminal time

§7. Equal positions give equal incoming velocities in
the open cells. Reversing the geodesics recovers both centers
and both angles, including segments in the cores.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius

variable {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem band_moment_cell_labels (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p q : E3} (hpZ : p ∈ fluxContributing S P V d k)
    (hqZ : q ∈ fluxContributing S P V d k)
    {t u θ φ : ℝ} (hθ : θ ∈ Θ) (hφ : φ ∈ Θ)
    (ht : t ∈ Ioo 0 (T p θ)) (hu : u ∈ Ioo 0 (T q φ))
    (he : (A p (t,θ)).1 = (A q (u,φ)).1) :
    p = q ∧ t = u ∧ θ = φ := by
  obtain ⟨_,hPK,_,hsep,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  have hPS : P ⊆ S := hPK.trans inter_subset_left
  obtain ⟨⟨a,b,δ,hδ,_,_,_,hA,h0,hinj⟩,_,_,_,hstop⟩ := hfan p hpZ
  obtain ⟨⟨_,_,ε,hε,_,_,_,hB,h1,_⟩,_,_,_,hstop'⟩ := hfan q hqZ
  have hp₀ : (A p (0,θ)).1 = p := congrArg Prod.fst (h0 θ)
  have hq₀ : (A q (0,φ)).1 = q := congrArg Prod.fst (h1 φ)
  obtain ⟨hT,hs₁,_,hinc,_⟩ := hstop θ hθ
  obtain ⟨hU,hs₂,_,hinc',_⟩ := hstop' φ hφ
  have hv : (A p (t,θ)).2 = (A q (u,φ)).2 := by
    have hg := (hinc t ht).2
    rw [he,(hinc' u hu).2] at hg
    exact (singleton_eq_singleton_iff.mp hg).symm
  have hl := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hpZ.1))) (by norm_num : (0:ℝ) < 20)
  have hl' := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hqZ.1))) (by norm_num : (0:ℝ) < 20)
  obtain ⟨_,_,_,hm⟩ := flux_endpoint_prefix hs hPS hpZ.1 hd hk hδ hA hp₀ hT
    ((hs₁ _ ⟨(mul_pos zero_lt_two hl).le.trans hT.1,hT.2⟩).mpr le_rfl)
  obtain ⟨_,_,_,hn⟩ := flux_endpoint_prefix hs hPS hqZ.1 hd hk hε hB hq₀ hU
    ((hs₂ _ ⟨(mul_pos zero_lt_two hl').le.trans hU.1,hU.2⟩).mpr le_rfl)
  have h := flux_terminal
    (γ := fun r => (A p (r,θ)).1) (V := fun r => (A p (r,θ)).2)
    (β := fun r => (A q (r,φ)).1) (W := fun r => (A q (r,φ)).2)
    hs hp ho hPS hd hk hsep (show (A p (0,θ)).1 ∈ P by rw [hp₀];exact hpZ.1)
    (show (A q (0,φ)).1 ∈ P by rw [hq₀];exact hqZ.1)
    (fun r h => (hA r h θ).1) (fun r h => (hB r h φ).1) hδ hε
    ⟨ht.1.le,ht.2.trans hT.2⟩ ⟨hu.1.le,hu.2.trans hU.2⟩
    (fun r h => by simpa only [hp₀] using (hm r ⟨h.1,h.2.trans ht.2.le⟩).2.2)
    (fun r h => by simpa only [hq₀] using (hn r ⟨h.1,h.2.trans hu.2.le⟩).2.2)
    (by simpa only [hp₀] using (hm t ⟨ht.1.le,ht.2.le⟩).1)
    (by simpa only [hq₀] using (hn u ⟨hu.1.le,hu.2.le⟩).1) he hv
  have hpq := hp₀.symm.trans (h.1.trans hq₀)
  have hv' : (A p (0,θ)).2 = (A q (0,φ)).2 := h.2.2.2 (left_mem_Icc.mpr ht.1.le)
  rw [← hpq,h0,h0] at hv'
  exact ⟨hpq,h.2.1,hinj hθ hφ hv'⟩

end RemovableSingularityLean.Weights
