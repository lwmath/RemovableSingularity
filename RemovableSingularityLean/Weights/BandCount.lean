/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandReturn
public import RemovableSingularityLean.Weights.BandFinite
public import RemovableSingularityLean.Weights.BandMargins
import RemovableSingularityLean.Weights.InitialEnlarge
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting the intersections on the actual normal segment

§6. All signed hits, including both endpoints
and the central atom, are in the preceding band. Every noncentral
hit gives an isolating graph for itself and the center.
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

theorem band_segment_inside {x n : E3} {T : ℝ} (hn : ‖n‖ = 1)
    (hx : 0 < ‖x‖) (hx' : ‖x‖ ≤ 1/2) (hT : T ≤ 1/4) (t : ℝ) (ht : |t| ≤ T) :
    bandPoint x n t ∈ P₀ := by
  let y := bandPoint x n t
  have hd : ‖y - x‖ ≤ 1 / 4 * ‖x‖ := by
    rw [band_point_dist hn]
    exact mul_le_mul_of_nonneg_right (ht.trans hT) hx.le
  refine ⟨mem_ball_zero_iff.mpr ?_,?_⟩
  · change ‖y‖ < 1
    linarith only [norm_le_norm_sub_add y x,hx',hd]
  · intro h
    change y = 0 at h
    rw [h,zero_sub,norm_neg] at hd
    linarith only [hd,hx]

theorem band_count {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ M : ℝ in atTop, ∀ i : ℕ, ∀ x ∈ S ∩ countBand M (i+1),
      let L := δ * M
      bandCutoff L / 10 < relativeCurvatureRadius S x →
      ∀ n : E3, n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      let A := bandAtoms S x n (bandLength L)
      0 ∈ A ∧ A.Finite ∧
      ∀ t ∈ A, bandPoint x n t ∈ S ∩ countBand M i ∧
        bandCutoff L / 20 < relativeCurvatureRadius S (bandPoint x n t) := by
  obtain ⟨C,H,_,_,hcomp⟩ := h
  filter_upwards [hcomp δ hd 1 (1/4) (by norm_num),band_length_small hd,
    initial_small (by norm_num : (0:ℝ) < 1/2) 0] with M hm hT hsmall
  intro i x hx L hcut n hn A
  have hx' := count_band_subset _ _ hx.2
  obtain ⟨hr,_,hhalf⟩ := hsmall x hx'
  have hn' : ‖n‖ = 1 := by
    rcases hn with rfl|rfl <;> simp only [norm_neg,norm_gapBaseNormal hs hx.1]
  have hL : 0 < bandCutoff L := Real.exp_pos _
  have hS : 0 < cappedRadius S (‖x‖ / 100) x := cappedRadius_pos hs (by positivity) hx.1
  obtain ⟨hratio,hgraph⟩ := hm x ⟨hx.1,hx'⟩
  have hnear (t) (ht : t ∈ A) : |t| * ‖x‖ ≤ 1 * bandIntermediate L * ‖x‖ := by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (ht.1.trans hT.2) hr.le
  refine ⟨⟨by rw [abs_zero];exact (Real.exp_pos _).le,by simpa [bandPoint] using hx.1⟩,?_,?_⟩
  · have hk := band_atoms_compact hp (band_segment_inside hn' hr hhalf hT.1)
    refine band_atoms_finite hr hn' (div_pos hS (by norm_num : (0 : ℝ) < 16384))
      (C := C) (H := H) (ε := 1/4) hk ?_
    intro t ht ht'
    have hside : ∃ e : E3, (e = n ∨ e = -n) ∧ x + (|t| * ‖x‖) • e = bandPoint x n t := by
      rcases lt_or_gt_of_ne ht' with hneg|hpos
      · exact ⟨-n,Or.inr rfl,by rw [abs_of_neg hneg,neg_mul,neg_smul,smul_neg,neg_neg];rfl⟩
      exact ⟨n,Or.inl rfl,by rw [abs_of_pos hpos];rfl⟩
    obtain ⟨e,he,heq⟩ := hside
    have he' : e = gapBaseNormal S x x ∨ e = -gapBaseNormal S x x := by
      rcases he with rfl|rfl
      · exact hn
      rcases hn with rfl|rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
    refine ⟨e,he,heq,hgraph (by linarith only [hcut,hL]) e he' _
      (mul_pos (abs_pos.mpr ht') hr) (hnear t ht) ?_⟩
    rw [heq]
    exact ht.2
  intro t ht
  have H' := hratio (by linarith only [hcut,hL]) _ ht.2
    (by rw [band_point_dist hn']; exact hnear t ht)
  have hy := count_band_return hx.2 H'.1
  exact ⟨⟨ht.2,hy⟩,count_band_radius hr hy.1 hcut H'.1 H'.2⟩

end RemovableSingularityLean.Weights
