/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxWalkVariation

/-!
# Variation for a reversed walk

§5. Reverse the order of the arcs and reflect their
arclength coordinates, including the values used at each junction.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal
local notation "E" => ENNReal.ofReal

variable {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop}
    {f : ι → ℝ → ℝ} {w : ι → ℝ → ℝ≥0∞} {H : ℝ → ℝ≥0∞}
    {t x y : ℝ} {i j : ι} {p : List ι}

theorem flux_walk_variation_back (hf : ∀ j, 0 < L j → ∀ u v, 0 ≤ u → u ≤ v → v ≤ L j →
      E |f j v - f j u| ≤ ∫⁻ z in Ioc u v, w j z)
    (hH : ∀ t, 0 ≤ t → ∀ p j y, FluxShiftWalk L R t p j i y x → w j y ≤ H t)
    (hjoin : ∀ k j, R k j → f k (L k) = f j 0) (ht : 0 ≤ t)
    (hp : FluxShiftWalk L R t p j i y x) :
    E |f j y - f i x| ≤ ∫⁻ z in Ioc 0 t, H z := by
  let f' := fun k z => f k (L k - z)
  let w' := fun k z => w k (L k - z)
  have he (k) (hk : 0 < L k) (u v) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L k) :
      E |f' k v - f' k u| ≤ ∫⁻ z in Ioc u v, w' k z := by
    unfold f' w'
    rw [abs_sub_comm,← flux_walk_reflect]
    exact hf k hk _ _ (sub_nonneg.mpr hv) (sub_le_sub_left huv _) (sub_le_self _ hu)
  have hjoin' (k l) (h : R l k) : f' k (L k) = f' l 0 := by
    simpa only [f',sub_self,sub_zero] using (hjoin l k h).symm
  have hh (s) (hs : 0 ≤ s) (q k z)
      (hq : FluxShiftWalk L (fun k l => R l k) s q i k (L i - x) z) : w' k z ≤ H s := by
    exact hH s hs q.reverse k _ (by simpa only [sub_sub_cancel] using flux_shift_walk_reverse hq)
  obtain ⟨hi,hj,hc,hl,hx,hy,hs⟩ := flux_shift_walk_reverse hp
  have h := flux_walk_variation he hh hjoin' ht hi hj hc hl hx ⟨hy.1,hy.2.le⟩ hs
  simpa only [f',sub_sub_cancel] using h

end RemovableSingularityLean.IntrinsicFlux
