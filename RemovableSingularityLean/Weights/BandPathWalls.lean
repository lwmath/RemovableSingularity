/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathOrder
public import RemovableSingularityLean.Weights.BandPathLift
public import RemovableSingularityLean.Weights.BandSegmentTransverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Transversality and the actual lifts for the enlarged segment
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

theorem band_path_walls (hs : embedded_surface S) (h : bandNeighbors S)
    (hd : ∀ i, 0 < δ i) (N : ℕ) :
    ∃ C K : ℝ, 1 ≤ C ∧ ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ x ∈ countDomain S M δ (i+1), ∀ n : E3 → E3,
      (gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x) →
      let T := bandIntermediate (δ (i+1)*M)
      let b := cappedRadius S (‖x‖ / 100) x / 16384
      ‖n x‖ = 1 ∧ bandCrosses S n T x ∧
      ∀ t ∈ bandAtoms S x (n x) T, t ≠ 0 →
        ∃ e : E3, (e = n x ∨ e = -n x) ∧ x + (|t| * ‖x‖) • e = bandPoint x (n x) t ∧
          tubeFixedHeight S x e b (|t| * ‖x‖) C K (1/4) := by
  obtain ⟨C,K,hC,_,hcomp⟩ := h
  refine ⟨C,K,hC,(Finset.eventually_all _).mpr ?_⟩
  intro i _
  filter_upwards [hcomp _ (hd (i+1)) 1 (1/4) (by norm_num)] with M hm
  intro x hx n hn T b
  have hr : 0 < ‖x‖ := hx.1.2.1
  have hb : 0 < b := div_pos (cappedRadius_pos hs (by positivity) hx.1.1) (by norm_num)
  have hw (t) (ht : t ∈ bandAtoms S x (n x) T) (ht' : t ≠ 0) :
      ∃ e : E3, (e = n x ∨ e = -n x) ∧ x + (|t| * ‖x‖) • e = bandPoint x (n x) t ∧
        tubeFixedHeight S x e b (|t| * ‖x‖) C K (1/4) := by
    obtain ⟨e,he,heq⟩ : ∃ e : E3, (e = n x ∨ e = -n x) ∧
        x + (|t| * ‖x‖) • e = bandPoint x (n x) t := by
      rcases lt_or_gt_of_ne ht' with hneg|hpos
      · exact ⟨-n x,Or.inr rfl,by rw [abs_of_neg hneg,neg_mul,neg_smul,smul_neg,neg_neg];rfl⟩
      exact ⟨n x,Or.inl rfl,by rw [abs_of_pos hpos];rfl⟩
    have he' : e = gapBaseNormal S x x ∨ e = -gapBaseNormal S x x := by
      rcases he with h|h <;> rcases hn with h'|h' <;> simp [h,h']
    have hcut := hx.2.resolve_left (by omega)
    have hc : 0 < bandCutoff (δ (i+1)*M) := Real.exp_pos _
    exact ⟨e,he,heq,(hm x ⟨hx.1.1,count_band_subset _ _ hx.1.2⟩).2
      (by linarith only [hcut,hc]) e he' _ (mul_pos (abs_pos.mpr ht') hr)
      (by rw [one_mul]; exact mul_le_mul_of_nonneg_right ht.1 hr.le) (heq.symm ▸ ht.2)⟩
  refine ⟨?_,?_,hw⟩
  · have H := norm_gapBaseNormal hs hx.1.1
    rcases hn with h|h <;> simpa only [h,norm_neg] using H
  intro t ht
  by_cases ht' : t = 0
  · subst t
    obtain ⟨f,hf,hne⟩ := band_center_transverse hs hx.1.1
    simp only [bandPoint,zero_mul,zero_smul,add_zero]
    refine ⟨f,hf,?_⟩
    rcases hn with h|h <;> simpa only [h,map_neg,neg_ne_zero] using hne
  obtain ⟨e,he,heq,j,u,v,_,he',hj,_,hv,_,_,hv0,_⟩ := hw t ht ht'
  obtain ⟨f,hf⟩ := hs _ ht.2
  have hne := band_transverse hb hj hv he'
    (by rw [hv0,mul_div_cancel₀ _ hb.ne',heq]) hf
  refine ⟨f,hf,?_⟩
  rcases he with he|he <;> simpa only [he,map_neg,neg_ne_zero] using hne


end RemovableSingularityLean.Weights
