/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSeparate
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Disjoint intrinsic disks for all counted heights

§6. Use half the common physical graph radius. Given two
distinct heights we can always use a noncentral one, even when the
other point is the center.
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

@[expose] def bandDisk (S : Set E3) (y : E3) (s : ℝ) : Set E3 :=
  {z ∈ S | intrinsicEDist S y z < E (s / 32768)}

theorem band_disks {S : Set E3} (hs : embedded_surface S)
    (h : bandNeighbors S) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ M : ℝ in atTop, ∀ x ∈ S ∩ initialBand M 0,
      let L := δ * M
      let s := cappedRadius S (‖x‖ / 100) x
      bandCutoff L / 10 < relativeCurvatureRadius S x →
      ∀ n : E3, n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      let A := bandAtoms S x n (bandLength L)
      (∀ t ∈ A, let y := bandPoint x n t
        |‖y‖ / ‖x‖ - 1| ≤ 1 / 4 ∧ |cappedRadius S (‖y‖ / 100) y / s - 1| ≤ 1 / 4) ∧
      A.PairwiseDisjoint (fun t => bandDisk S (bandPoint x n t) s) := by
  obtain ⟨C,H,_,_,hcomp⟩ := h
  filter_upwards [hcomp δ hd 1 (1/4) (by norm_num),band_length_small hd] with M hm hT
  intro x hx L s hcut n hn A
  have hr := hx.2.1
  have hn' : ‖n‖ = 1 := by
    rcases hn with rfl|rfl <;> simp only [norm_neg,norm_gapBaseNormal hs hx.1]
  have hL : 0 < bandCutoff L := Real.exp_pos _
  have hs' : 0 < s := cappedRadius_pos hs (by positivity) hx.1
  obtain ⟨hratio,hgraph⟩ := hm x hx
  have hnear (t) (ht : t ∈ A) : |t| * ‖x‖ ≤ 1 * bandIntermediate L * ‖x‖ := by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (ht.1.trans hT.2) hr.le
  refine ⟨fun t ht => hratio (by linarith only [hcut,hL]) _ ht.2
    (by rw [band_point_dist hn']; exact hnear t ht),?_⟩
  have hsep (t) (ht : t ∈ A) (ht' : t ≠ 0) (b : ℝ) (hb : b ≠ t) :
      E (s / 16384) ≤ intrinsicEDist S (bandPoint x n t) (bandPoint x n b) := by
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
    apply band_separate hr hn' he (by positivity) heq _ hb (C := C) (H := H) (ε := 1/4)
    apply hgraph (by linarith only [hcut,hL]) e he' _ (mul_pos (abs_pos.mpr ht') hr) (hnear t ht)
    rw [heq]
    exact ht.2
  intro t ht b hb hne
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  have hu := (intrinsicEDist_triangle S (bandPoint x n t) z (bandPoint x n b)).trans_lt
    (ENNReal.add_lt_add hz.2 ((intrinsicEDist_comm _ _ _).trans_lt hz'.2))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show s / 32768 + s / 32768 = s / 16384 by ring] at hu
  by_cases h0 : t = 0
  · rw [intrinsicEDist_comm] at hu
    exact hu.not_ge (hsep b hb (h0 ▸ hne.symm) t hne)
  exact hu.not_ge (hsep t ht h0 b hne.symm)

end RemovableSingularityLean.Weights
