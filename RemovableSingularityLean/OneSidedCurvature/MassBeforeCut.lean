/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassAngle
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Removing final minimizing parameters

§2 and §4. On each ray delete the last minimizing distance
if it exists. No continuity of the cut time is necessary. A countable
compact exhaustion and rational separators keep the retained domain
σ-compact, while each discarded radial section is a subsingleton.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory
open scoped ENNReal

local notation "Q" => ℝ × ℝ

@[expose] def massBeforeCut (D : Set Q) : Set Q :=
  {q ∈ D | ∃ r, q.1 < r ∧ (r,q.2) ∈ D}

theorem mass_before_cut {D : Set Q} (hD : IsSigmaCompact D) :
    IsSigmaCompact (massBeforeCut D) ∧ volume (D \ massBeforeCut D) = 0 := by
  obtain ⟨K,hK,he⟩ := hD
  have hd : MeasurableSet D := he ▸ MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hsub (n) : K n ⊆ D := (subset_iUnion K n).trans he.le
  let A (n m : ℕ) (a b : ℚ) : Set Q :=
    Prod.fst '' ((K n ×ˢ K m) ∩ {p : Q × Q | p.1.2 = p.2.2 ∧
      p.1.1 ≤ (a : ℝ) ∧ (b : ℝ) ≤ p.2.1})
  have hk (n m a b) : IsCompact (A n m a b) := by
    refine IsCompact.image ?_ continuous_fst
    exact ((hK n).prod (hK m)).inter_right
      ((isClosed_eq (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)).inter
        ((isClosed_le (continuous_fst.comp continuous_fst) continuous_const).inter
          (isClosed_le continuous_const (continuous_fst.comp continuous_snd))))
  have heq : massBeforeCut D = ⋃ n, ⋃ m, ⋃ a, ⋃ b ∈ Ioi a, A n m a b := by
    ext q
    constructor
    · rintro ⟨hq,r,hr,hrD⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp (he.symm ▸ hq : q ∈ ⋃ n, K n)
      obtain ⟨m,hm⟩ := mem_iUnion.mp (he.symm ▸ hrD : (r,q.2) ∈ ⋃ n, K n)
      obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hr
      obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ha'
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨a,mem_iUnion₂.mpr
        ⟨b,Rat.cast_lt.mp hb,(q,(r,q.2)),⟨⟨hn,hm⟩,rfl,ha.le,hb'.le⟩,rfl⟩⟩⟩⟩
    · simp only [mem_iUnion, mem_Ioi]
      rintro ⟨n,m,a,b,hab,⟨p,v⟩,⟨⟨hp,hv⟩,hθ,ha,hb⟩,rfl⟩
      refine ⟨hsub n hp,v.1,ha.trans_lt ((Rat.cast_lt.mpr hab).trans_le hb),?_⟩
      change (v.1,p.2) ∈ D
      change p.2 = v.2 at hθ
      rw [hθ]
      exact hsub m hv
  have hs : IsSigmaCompact (massBeforeCut D) := by
    rw [heq]
    exact isSigmaCompact_iUnion _ fun n => isSigmaCompact_iUnion _ fun m =>
      isSigmaCompact_iUnion _ fun a => isSigmaCompact_biUnion (to_countable _)
        fun b _ => (hk n m a b).isSigmaCompact
  refine ⟨hs,?_⟩
  have hm : MeasurableSet (massBeforeCut D) := by
    obtain ⟨A,hA,hcov⟩ := hs
    rw [← hcov]
    exact MeasurableSet.iUnion fun n => (hA n).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (hd.diff hm)]
  refine Eq.trans (b := ∫⁻ _ : ℝ, (0 : ℝ≥0∞)) (lintegral_congr fun θ => ?_) lintegral_zero
  have hsing : ((fun r => (r,θ)) ⁻¹' (D \ massBeforeCut D)).Subsingleton := by
    intro x hx y hy
    exact le_antisymm (not_lt.mp fun h => hy.2 ⟨hy.1,x,h,hx.1⟩)
      (not_lt.mp fun h => hx.2 ⟨hx.1,y,h,hy.1⟩)
  exact hsing.finite.measure_zero volume

end RemovableSingularityLean.OneSidedCurvature
