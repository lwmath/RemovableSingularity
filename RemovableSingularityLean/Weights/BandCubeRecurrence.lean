/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandProjectedRec
public import RemovableSingularityLean.Weights.BandFrozenLine
public import RemovableSingularityLean.OrderedLine.WeightInteriorMatrix

/-!
# The two normal averages in the recurrence

§6. The labels of the normal frame at its center
are the actual signed distances. Both averages therefore use exactly
the normal fiber that occurs in the comparison with the vertical list.
-/

public section

namespace RemovableSingularityLean.Weights

open LocalGeometry OneSidedCurvature Real OrderedLine MeasureTheory
open scoped RealInnerProductSpace Topology

theorem band_cube_recurrence {S : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
    {s : Finset ℝ} {a : ℝ → E3 → ℝ} {g : ℝ → ℝ} {θ L J M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
    (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z) (hθ : 0 < θ)
    (hg : Continuous g) (hs : Function.support g ⊆ Set.Icc (L-J) (L+J)) :
    let T := bandLength (δ (i+1)*M)
    let b := fun y => a y x
    let m := fun y => bandMass W (p x) (n x) (b y)
    let Z := fun y => svProj (gapBaseNormal S x x) (bandZ S W θ (bandHit p n a y x))
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let w := bandMass W x (n x)
    let V := fun y => bandZ S W θ (bandPoint x (n x) y)
    (∀ y ∈ s, 0 < w y) ∧
    (∫ u, bandH g θ s b m T Z u ∂biasMeasure) =
      svProj (n x) (interiorAverage s w g θ T V 0) ∧
    (∫ u, bandA g θ s 0 b m T Y u ∂biasMeasure) = vectorDropAverage s w g θ T Y 0 := by
  intro T b m Z Y w V
  obtain ⟨hp,_,_,_,_,_,hn,h0,_,ha,_,hc,_⟩ := hf
  have hb (y) (hy : y ∈ s) : b y = y := ha y hy
  have hi : Set.InjOn b s := fun y hy z hz h => (hb y hy).symm.trans (h.trans (hb z hz))
  have he : s.image b = s := Finset.image_congr hb |>.trans Finset.image_id
  have hm : m = w ∘ b := by unfold m w;rw [hp];rfl
  have hpos (y) (hy : y ∈ s) : 0 < w y := by
    have H := hw _ (hc y hy).2.2.2
    rwa [bandHit,hp,ha y hy] at H
  have hp' : svProj (gapBaseNormal S x x) = svProj (n x) := by
    have h := hn.self_of_nhds
    rw [hp] at h
    rcases h with h|h
    · rw [h]
    rw [h]
    apply ContinuousLinearMap.ext
    intro v
    change v - ⟪-n x,v⟫ • (-n x) = v - ⟪n x,v⟫ • n x
    rw [inner_neg_left,neg_smul,smul_neg,neg_neg]
  refine ⟨hpos,?_,?_⟩
  · have hZ : Z = (svProj (n x) ∘ V) ∘ b := by
      unfold Z V b bandHit
      rw [hp,hp']
      rfl
    rw [hZ,hm,band_line_interior hi (hb 0 h0),he,hb 0 h0,
      interiorAverage_matrix hpos h0 hθ hg hs,interiorAverage_matrix hpos h0 hθ hg hs]
    simp only [map_sum,map_smul,Function.comp_apply]
  have hY : (∫ u, bandA g θ s 0 b m T Y u ∂biasMeasure) =
      ∫ u, bandA g θ s 0 b m T (Y ∘ b) u ∂biasMeasure := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    unfold bandA bandBoundary
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Function.comp_apply,hb y (Finset.mem_filter.mp hy).1]
  have hint : Integrable g :=
    hg.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  rw [hY,hm,band_line_drop hi (hb 0 h0) h0 (by rw [he]; exact hpos) hg hint,he,hb 0 h0]

end RemovableSingularityLean.Weights
