/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCommonCenter
public import RemovableSingularityLean.OneSidedCurvature.TubeBandCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite ordered graph family at the cube center

§6. Isolation is needed only at the central normal. Use
relative openness in the physical surface to propagate the ordering.
-/

public section

namespace RemovableSingularityLean.Weights

open Metric Set OneSidedCurvature LocalGeometry RemovalCriteria Filter
open scoped RealInnerProductSpace Topology ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "D" => fderiv ℝ

variable {S : Set E3} {c e : E3} {a : ℝ} {i j : Plane →ₗᵢ[ℝ] E3}

@[expose] def bandCommonList (S : Set E3) (c e : E3) (a T : ℝ)
    (j : Plane →ₗᵢ[ℝ] E3) (u : ℝ → Plane → ℝ) : Prop :=
  let A := bandAtoms S c e T
  ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w) ∧ A.Finite ∧ 0 ∈ A ∧
  D (u 0) 0 = 0 ∧ (∀ z ∈ ball 0 1, ‖D (u 0) z‖ ≤ 54 * ‖z‖) ∧
  (∀ t ∈ A, tubeWallUnit S c e a j (u t) ∧ u t 0 = t*‖c‖/a ∧ |u t 0| ≤ 1/16 ∧
    ∀ z ∈ ball 0 1, ‖D (u t) z‖ ≤ 1/12) ∧
  ∀ z ∈ ball 0 1, StrictMonoOn (fun t => u t z) A

theorem band_common_list {T C K ε : ℝ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : c ∈ S) (hr : 0 < ‖c‖)
    (hb : closedBall c (cappedRadius S (‖c‖/100) c) ⊆ P₀)
    (hle : cappedRadius S (‖c‖/100) c ≤ 1)
    (hT : 0 < T)
    (hsmall : T * ‖c‖ ≤ cappedRadius S (‖c‖/100) c / 16384 / 16)
    (hlift : ∀ n : E3, n = gapBaseNormal S c c ∨ n = -gapBaseNormal S c c →
      ∀ t : ℝ, 0 < t → t ≤ T * ‖c‖ → c + t • n ∈ S →
        tubeFixedHeight S c n (cappedRadius S (‖c‖/100) c / 16384) t C K ε) :
    ∃ (j : Plane →ₗᵢ[ℝ] E3) (u : ℝ → Plane → ℝ),
      bandCommonList S c (gapBaseNormal S c c) (cappedRadius S (‖c‖/100) c / 16384) T j u := by
  classical
  let e := gapBaseNormal S c c
  let a := cappedRadius S (‖c‖/100) c / 16384
  let A := bandAtoms S c e T
  have he : ‖e‖ = 1 := norm_gapBaseNormal hs hc
  have hs₀ := cappedRadius_pos hs (by positivity : 0 < ‖c‖/100) hc
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨j,v,hj,hv,hv0,hdv,hd⟩ := band_common_center hs hp hc hr hb hle
  have ht (t : ℝ) (h : |t| ≤ T) : |t| * ‖c‖ ≤ a / 16 :=
    (mul_le_mul_of_nonneg_right h hr.le).trans hsmall
  have h0 : (0:ℝ) ∈ A := ⟨by rw [abs_zero];exact hT.le,by simpa [bandPoint] using hc⟩
  have hh (t) (h : t ∈ A) : ∃ f : Plane → ℝ, tubeWallUnit S c e a j f ∧
      f 0 = t*‖c‖/a ∧ (∀ z ∈ ball 0 1, ‖D f z‖ ≤ 1/12) ∧ (t = 0 → f = v) := by
    by_cases hz : t = 0
    · subst t
      exact ⟨v,hv,by simp [hv0],fun z hz => (hd z hz).1,fun _ => rfl⟩
    have H : tubeFixedHeight S c e a (t*‖c‖) C K ε ∨
        tubeFixedHeight S c (-e) a (-(t*‖c‖)) C K ε := by
      rcases lt_or_gt_of_ne hz with hn|hn
      · right
        apply hlift _ (Or.inr rfl) _ (neg_pos.mpr (mul_neg_of_neg_of_pos hn hr))
        · rw [← neg_mul,← abs_of_neg hn]
          exact mul_le_mul_of_nonneg_right h.1 hr.le
        simpa only [neg_smul,smul_neg,neg_neg,bandPoint] using h.2
      left
      exact hlift _ (Or.inl rfl) _ (mul_pos hn hr)
        (mul_le_mul_of_nonneg_right ((le_abs_self t).trans h.1) hr.le) h.2
    obtain ⟨f,hf,hf0,hdf⟩ := band_common_side hs ha he hj H
    exact ⟨f,hf,hf0,hdf,fun h => (hz h).elim⟩
  choose! u hu hu0 hdu hzero using hh
  have hk : IsCompact A := by
    apply band_atoms_compact hp
    intro t h
    apply hb
    rw [mem_closedBall,dist_eq_norm,band_point_dist he]
    have h' := ht t h
    unfold a at h'
    linarith only [h',hs₀]
  have hfin : A.Finite := by
    apply hk.finite
    rw [isDiscrete_iff_nhdsWithin]
    intro t h
    refine le_antisymm ?_ (pure_le_nhdsWithin h)
    rw [← principal_singleton,le_principal_iff]
    apply band_atom_isolated hr he (Or.inl rfl) ha hj (hu t h)
    rw [hu0 t h,mul_div_cancel₀ _ ha.ne']
    rfl
  refine ⟨j,u,he,hj,hfin,h0,by rw [hzero 0 h0 rfl];exact hdv,
    fun z hz => by rw [hzero 0 h0 rfl];exact (hd z hz).2,?_,?_⟩
  · intro t h
    refine ⟨hu t h,hu0 t h,?_,hdu t h⟩
    rw [hu0 t h,abs_div,abs_of_pos ha,abs_mul,abs_norm,div_le_iff₀ ha]
    exact (ht t h.1).trans_eq (by ring)
  intro z hz t h u' h' hlt
  apply tube_frame_order ha he hj (hu t h) (hu u' h') _ z hz
  rw [hu0 t h,hu0 u' h']
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hr) ha

end RemovableSingularityLean.Weights
