/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandDiskFamily
public import RemovableSingularityLean.Weights.BandDiskCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Summing the cost of the normal intersections

§6. A bound for the preceding inverse moment and a comparison
factor for the previous weight on small intrinsic balls give a single
mass bound for every counted line. No moment of the new weight occurs.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

theorem band_disk_sum :
    ∃ B : ℝ, 0 < B ∧ ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ →
    bandNeighbors S → ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      let V := countInterior S M δ i
      ∀ (W : E3 → ℝ) (D K : ℝ), 0 < D → 0 ≤ K →
      (∀ y ∈ V, 0 ≤ W y) →
      (∀ y ∈ V, ∀ z ∈ V, intrinsicEDist S y z < E (cappedRadius S (‖y‖ / 100) y / 16384) →
        W y ≤ D * W z) →
      (∫⁻ z in V, E (W z * relativeCurvatureRadius S z ^ (-2 : ℝ)) ∂radialMeasure) ≤ E K →
      ∀ x ∈ countDomain S M δ (i+1),
      ∀ n : E3, n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      let T := bandLength (δ (i+1)*M)
      (∑ t ∈ bandSupport S x n T, bandMass W x n t) ≤ B * D * K := by
  obtain ⟨b,hb,hb'⟩ := band_disk_family
  refine ⟨4 / b,by positivity,?_⟩
  intro S hs hp h δ hd hstep N
  filter_upwards [hb' hs hp h hd hstep N] with M hm
  intro i hi V W D K hD hK hw hcomp hmoment x hx n hn T
  let F := bandSupport S x n T
  let s := cappedRadius S (‖x‖ / 100) x
  let U := fun t => bandDisk S (bandPoint x n t) s
  obtain ⟨hs',hdis,hdisk⟩ := hm i hi x hx n hn
  have hsub : (⋃ t ∈ F, U t) ⊆ V := iUnion₂_subset fun t ht => (hdisk t ht).2.2.2.1
  have hsum := (lintegral_mono_set hsub).trans hmoment
  rw [lintegral_biUnion_finset hdis (fun t ht => (hdisk t ht).1)] at hsum
  have hpos (t) (ht : t ∈ F) : 0 ≤ bandMass W x n t :=
    hw _ ((hdisk t ht).2.2.2.1 (hdisk t ht).2.2.1)
  have he : b / (4*D) * (∑ t ∈ F, bandMass W x n t) ≤ K := by
    apply (ENNReal.ofReal_le_ofReal_iff hK).mp
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
      (fun t ht => mul_nonneg (by positivity) (hpos t ht))]
    refine (Finset.sum_le_sum ?_).trans hsum
    intro t ht
    obtain ⟨hmeas,ha,hy,hu,hc⟩ := hdisk t ht
    refine band_disk_cost hs hp hD hb hs' (hpos t ht) hmeas ha (W := W) ?_
    intro z hz
    refine ⟨(hc z hz).2,hcomp _ (hu hy) z (hu hz) ?_⟩
    exact hz.2.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [(hc _ hy).1]))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at he
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hb]
  linarith only [he]

end RemovableSingularityLean.Weights
