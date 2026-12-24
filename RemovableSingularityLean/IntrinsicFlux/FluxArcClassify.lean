/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcEnd
import RemovableSingularityLean.IntrinsicFlux.FluxLevelSlice

/-!
# Classification of the ends of each positive-length arc

§5. The common regular levels avoid all seam heights.
Periodicity identifies the two seam representatives, while the
oriented stopping derivative labels each interior crossing.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real ContDiff
open MeasureTheory Filter

local notation "Q" => ℝ × ℝ

theorem flux_arc_classify {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} {ε : fluxContributing S P V d k → ℝ}
    {a : fluxContributing S P V d k → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) :
    let Z := fluxContributing S P V d k
    let l := fun p => k * cappedRadius S d p / 20
    let s := fluxRadius S P d k
    ∀ᵐ r : ℝ, ∀ i : ↥Z × ℕ, 0 < L i r →
      FluxArcEnd S s (A i.1) (T i.1) (ε i.1) (l i.1) r true (b i r) (g i (r,0)) ∧
      FluxArcEnd S s (A i.1) (T i.1) (ε i.1) (l i.1) r false (c i r) (g i (r,L i r)) := by
  intro Z l s
  filter_upwards [flux_level_fans hs hproper ho hd hk hsel] with r hr
  rintro ⟨p,n⟩ hL
  let τ := fluxClosedStop (T p)
  have hε := (ha.1.1 p).1
  obtain ⟨_,hper,hcont,hstop⟩ := flux_turn_continuous hs hproper ho hd hk hsel p.property
  obtain ⟨_,_,heq,hseam,_⟩ := flux_turn_lipschitz hs hproper ho hd hk hsel p.property
  have hreg := (hr.2.2 p).2
  obtain ⟨hI,_,harc,_⟩ := (ha.2 p).2 r
  obtain ⟨hlen,hends,_⟩ := harc n
  obtain ⟨hb,hc,hb',hc',ht,_,hg₀,hg₁⟩ := hends hL
  have hbc : b (p,n) r < c (p,n) r := (a p r).lt_iff_lt.mp (sub_pos.mp (hlen ▸ hL))
  have hi : Ioo (b (p,n) r) (c (p,n) r) ⊆ fluxOpenAngles (ε p) (l p) (T p) r := by
    intro u hu
    exact hI ▸ mem_iUnion.mpr ⟨n,hu⟩
  obtain ⟨hl,hbound⟩ := flux_open_boundary hε hcont hbc hb hc hi
  obtain ⟨hleft,hright⟩ := flux_open_sign hε hbc hi
  have hlabel (start : Bool) (u : ℝ) (x : E3)
      (hu : u ∈ Icc (b (p,n) r) (c (p,n) r))
      (hn : u ∉ fluxOpenAngles (ε p) (l p) (T p) r)
      (hdich : u = (if start then -π else π) ∨ u ∈ Ioo (-π) π)
      (hx : x = (A p (r-l p,ε p*u)).1)
      (hdir : l p + τ (ε p*u) = r → ContDiffAt ℝ 1 τ (ε p*u) → deriv τ (ε p*u) ≠ 0 →
        (if start then 0 < ε p * deriv τ (ε p*u) else ε p * deriv τ (ε p*u) < 0)) :
      FluxArcEnd S s (A p) (T p) (ε p) (l p) r start u x := by
    obtain ⟨hθ,hle,hcut⟩ := hbound u hu
    rw [hx]
    refine ⟨hl,?_⟩
    rcases hdich with hu' | hu'
    · have hπ : π ∈ Ioc (-π) π :=
        right_mem_Ioc.mpr ((neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos)
      have hangle : ε p*u = -π ∨ ε p*u = π := by
        rw [hu']
        cases start <;> rcases hε with h | h <;> simp [h]
      have hτ : τ (ε p*u) = τ π := by
        rcases hangle with h | h
        · rw [h]; exact hseam
        rw [h]
      have hlt : r < l p + τ π := by
        change r ≤ l p + τ (ε p*u) at hle
        rw [hτ] at hle
        exact lt_of_le_of_ne hle fun h =>
          lt_irrefl _ (hreg π (Ioc_subset_Icc_self hπ) h.symm).1.2
      have hθπ : π ∈ fluxLevelAngles (l p) r (T p) :=
        ⟨hπ,hl,by rw [← heq hπ]; exact hlt⟩
      obtain ⟨_,hval,_,hfree,_⟩ := ((flux_level_slice hs hd hk hsel p.property).2.2.2 r).2.2 π hθπ
      have hpos : (A p (r-l p,ε p*u)).1 = (A p (r-l p,π)).1 := by
        rcases hangle with h | h
        · rw [h]
          exact congrArg Prod.fst (by
            simpa only [two_mul,neg_add_cancel_left] using (hper _ ht (-π)).symm)
        rw [h]
      rw [hpos]
      exact ⟨hval,Or.inl ⟨hu',hlt,rfl,hfree⟩⟩
    have he := hcut hn hu'
    obtain ⟨hopen,hv,hC,hne⟩ := hreg _ hθ he
    have hrad : r-l p = τ (ε p*u) := by rw [← he,add_sub_cancel_left]
    rw [hrad]
    obtain ⟨_,_,hval,hint,_⟩ := hstop _ hθ
    exact ⟨hval.trans he,Or.inr ⟨hopen,he,rfl,hint.1,hv,hC,hdir he hC hne⟩⟩
  exact ⟨hlabel true _ _ (left_mem_Icc.mpr hbc.le) hb'
      (hb.eq_or_lt.imp Eq.symm fun h => ⟨h,hbc.trans_le hc⟩) hg₀ hleft,
    hlabel false _ _ (right_mem_Icc.mpr hbc.le) hc'
      (hc.eq_or_lt.imp id fun h => ⟨hb.trans_lt hbc,h⟩) hg₁ hright⟩

end RemovableSingularityLean.IntrinsicFlux
