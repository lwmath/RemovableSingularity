/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTransverse
public import RemovableSingularityLean.Weights.BandChartNormal
public import RemovableSingularityLean.Weights.BandDomain
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Transversality along each actual count segment

§6. A noncentral hit lies on a graph over the
plane orthogonal to the line, with either sign of its axis.
The center uses its own defining equation.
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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p n : X → E3} {z : X} {S : Set E3} {T : ℝ}

theorem band_segment_transverse (hs : embedded_surface S) (h : bandNeighbors S)
    {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      let n := gapBaseNormal S x x
      let T := bandLength (δ (i+1)*M)
      0 < ‖x‖ ∧ (∀ t : ℝ, |t| ≤ T → bandPoint x n t ∈ P₀) ∧
      ∀ t ∈ bandAtoms S x n T, ∃ f, defines_surface_at 2 f S (bandPoint x n t) ∧
        fderiv ℝ f (bandPoint x n t) n ≠ 0 := by
  obtain ⟨C,H,_,_,hcomp⟩ := h
  refine (Finset.eventually_all _).mpr ?_
  intro i _
  filter_upwards [hcomp _ (hd (i+1)) 1 (1/4) (by norm_num),band_length_small (hd (i+1)),
    initial_small (by norm_num : (0:ℝ) < 1/2) 0] with M hm hT hsmall
  intro x hx n T
  have hx' := count_band_subset _ _ hx.1.2
  obtain ⟨hr,_,hhalf⟩ := hsmall x hx'
  have hn : ‖n‖ = 1 := norm_gapBaseNormal hs hx.1.1
  refine ⟨hr,band_segment_inside hn hr hhalf hT.1,?_⟩
  intro t ht
  by_cases ht' : t = 0
  · subst t
    simpa only [bandPoint,zero_mul,zero_smul,add_zero] using band_center_transverse hs hx.1.1
  obtain ⟨e,he,heq⟩ : ∃ e : E3, (e = n ∨ e = -n) ∧
      x + (|t| * ‖x‖) • e = bandPoint x n t := by
    rcases lt_or_gt_of_ne ht' with hneg|hpos
    · exact ⟨-n,Or.inr rfl,by rw [abs_of_neg hneg,neg_mul,neg_smul,smul_neg,neg_neg];rfl⟩
    exact ⟨n,Or.inl rfl,by rw [abs_of_pos hpos];rfl⟩
  have hcut := hx.2.resolve_left (by omega)
  have hc : 0 < bandCutoff (δ (i+1)*M) := Real.exp_pos _
  have hnear := mul_le_mul_of_nonneg_right (ht.1.trans hT.2) hr.le
  obtain ⟨j,u,v,_,he',hj,_,hv,_,_,hv0,_⟩ := (hm x ⟨hx.1.1,hx'⟩).2
    (by linarith only [hcut,hc]) e he _ (mul_pos (abs_pos.mpr ht') hr)
    (by rw [one_mul]; exact hnear) (heq.symm ▸ ht.2)
  have ha := div_pos (cappedRadius_pos hs (by positivity : 0 < ‖x‖ / 100) hx.1.1)
    (by norm_num : (0:ℝ) < 16384)
  obtain ⟨f,hf⟩ := hs _ ht.2
  have hne := band_transverse ha hj hv he'
    (by rw [hv0,mul_div_cancel₀ _ ha.ne',heq]) hf
  refine ⟨f,hf,?_⟩
  rcases he with rfl|rfl
  · exact hne
  simpa only [map_neg,neg_ne_zero] using hne

end RemovableSingularityLean.Weights
