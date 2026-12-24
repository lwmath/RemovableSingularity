/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandDiskWindow
public import RemovableSingularityLean.Weights.BandDiskArea
import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Disjoint area in the interior at every count

§6. All disks fit in the preceding moment region and the
quadratic lower bound has the same constant at every step.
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

theorem band_disk_family :
    ∃ b : ℝ, 0 < b ∧ ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ →
    bandNeighbors S → ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ n : E3, n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      let s := cappedRadius S (‖x‖ / 100) x
      let F := bandSupport S x n (bandLength (δ (i+1)*M))
      let U := fun t => bandDisk S (bandPoint x n t) s
      0 < s ∧ (↑F : Set ℝ).PairwiseDisjoint U ∧
      ∀ t ∈ F, MeasurableSet (U t) ∧ E (b * s^2) ≤ μ (U t) ∧
        bandPoint x n t ∈ U t ∧ U t ⊆ countInterior S M δ i ∧
        ∀ z ∈ U t, s/2 ≤ cappedRadius S (‖z‖ / 100) z ∧
          cappedRadius S (‖z‖ / 100) z ≤ 2*s := by
  obtain ⟨b,hb,ha⟩ := band_disk_area
  refine ⟨b,hb,?_⟩
  intro S hs hp h δ hd hstep N
  refine (Finset.eventually_all _).mpr ?_
  intro i hi
  have hprev : ∀ᶠ M : ℝ in atTop, i ≠ 0 →
      2 * bandCutoff (δ i*M) ≤ bandCutoff (δ (i+1)*M) / 20 := by
    by_cases hz : i = 0
    · exact Eventually.of_forall fun _ hne => (hne hz).elim
    filter_upwards [band_previous_cutoff (hd i) (hd (i+1)) (hstep i (by omega))] with M hm
    exact fun _ => hm
  filter_upwards [band_domains hs hp h hd hstep N,band_disks hs h (hd (i+1)),hprev,
    initial_small (by norm_num : (0:ℝ) < 1/2) 0] with M hm hg hm' hsmall
  intro x hx n hn s F U
  have hcut := hx.2.resolve_left (by omega)
  have hr := hx.1.2.1
  have hs' : 0 < s := cappedRadius_pos hs (by positivity) hx.1.1
  obtain ⟨_,hf,hy⟩ := hm i hi x hx n hn
  obtain ⟨hcomp,hdis⟩ := hg x ⟨hx.1.1,count_band_subset _ _ hx.1.2⟩ hcut n hn
  have hmem (t) (ht : t ∈ F) := (mem_band_support hf t).mp ht
  refine ⟨hs',fun t ht u hu => hdis (hmem t ht) (hmem u hu),?_⟩
  intro t ht
  have hat := hmem t ht
  obtain ⟨hr',hc⟩ := hcomp t hat
  have hys := hat.2
  have hhalf := (hsmall _ (count_band_subset _ _ (hy t hat).1.1.2)).2.2
  obtain ⟨hmU,harea⟩ := ha hs hp hys hhalf hs' (by
    linarith only [(le_div_iff₀ hs').mp (show (3:ℝ)/4 ≤
      cappedRadius S (‖bandPoint x n t‖ / 100) (bandPoint x n t) / s by
        linarith only [(abs_le.mp hc).1]),hs'])
  have hw := band_disk_window hp hx.1.2 hys hcut hr' hc
  refine ⟨hmU,harea,⟨hys,?_⟩,?_,fun z hz => (hw z hz).2.2⟩
  · rw [intrinsicEDist_self hys]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  intro z hz
  obtain ⟨hband,hl,_⟩ := hw z hz
  exact ⟨⟨hz.1,hband⟩,or_iff_not_imp_left.mpr (fun hne => (hm' hne).trans_lt hl)⟩

end RemovableSingularityLean.Weights
