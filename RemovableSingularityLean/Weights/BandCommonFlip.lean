/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCommonList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Change orientation on the common disk

§6. Reverse the order of the labels and
the signs of their profiles at the same time.
-/

public section

namespace RemovableSingularityLean.Weights

open Metric Set OneSidedCurvature LocalGeometry RemovalCriteria Filter
open scoped RealInnerProductSpace Topology ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "D" => fderiv ℝ

variable {S : Set E3} {c e : E3} {a : ℝ} {i j : Plane →ₗᵢ[ℝ] E3}

theorem band_common_flip {u : ℝ → Plane → ℝ} {T : ℝ} (hs : embedded_surface S)
    (ha : 0 < a) (h : bandCommonList S c e a T j u) :
    bandCommonList S c (-e) a T j (fun t => -u (-t)) := by
  obtain ⟨he,hj,hfin,h0,hD,hd,hu,ho⟩ := h
  have he' : ‖-e‖ = 1 := by rw [norm_neg,he]
  have hj' (w) : ⟪-e,w⟫ = 0 ↔ ∃ z, j z = w := by
    rw [inner_neg_left,neg_eq_zero,hj]
  have hm (t : ℝ) : t ∈ bandAtoms S c (-e) T ↔ -t ∈ bandAtoms S c e T := by
    simp [bandAtoms,bandPoint,neg_mul]
  have hfin' : (bandAtoms S c (-e) T).Finite :=
    (hfin.preimage neg_injective.injOn).subset fun t ht => (hm t).mp ht
  unfold bandCommonList
  dsimp only
  refine ⟨he',hj',hfin',by rw [hm,neg_zero];exact h0,
    by rw [neg_zero,fderiv_neg,hD,neg_zero],?_,?_,?_⟩
  · intro z hz
    rw [neg_zero,fderiv_neg,norm_neg]
    exact hd z hz
  · intro t ht
    obtain ⟨hv,hv0,hv',hdv⟩ := hu _ ((hm _).mp ht)
    have H (z) (hz : z ∈ ball (0:Plane) 1) : ‖D (-u (-t)) z‖ ≤ 1/12 := by
      rw [fderiv_neg,norm_neg]
      exact hdv z hz
    refine ⟨tube_tangent_base hs ha he' hj' (fun z hz => (hv.1 z hz).neg)
      (fun z hz => (H z hz).trans (by norm_num)) ?_,?_,?_,H⟩
    · intro z hz
      simpa only [Pi.neg_apply,neg_smul,smul_neg,neg_neg] using (hv.2.2 z hz).1
    · rw [Pi.neg_apply,hv0,neg_mul,neg_div,neg_neg]
    rw [Pi.neg_apply,abs_neg]
    exact hv'
  intro z hz s hs t ht hst
  exact neg_lt_neg (ho z hz ((hm _).mp ht) ((hm _).mp hs) (neg_lt_neg hst))

end RemovableSingularityLean.Weights
