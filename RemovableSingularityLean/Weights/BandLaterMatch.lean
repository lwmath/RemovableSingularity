/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLaterMass
public import RemovableSingularityLean.Weights.BandLaterPhi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching a later count to the normal at a displaced center

§6. Every relevant old label is a vertical sheet in
the chart. Its new label is the height on the actual tilted ray.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Real OneSidedCurvature LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

variable {S : Set E3} {c e : E3} {a L : ℝ} {j : Plane →ₗᵢ[ℝ] E3}
  {u : ℝ → Plane → ℝ} {y : Plane}

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


theorem band_later_match {M θ B K p T : ℝ} {δ : ℕ → ℝ} {i : ℕ} {W : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hw : ∀ x ∈ countDomain S M δ i, 0 < W x)
    (hreg : bandRegular E3 S (countDomain S M δ i) W) (hθ : |θ| ≤ 1) (hB : 0 ≤ B)
    (hZ : ∀ x ∈ countDomain S M δ i, relativeCurvatureRadius S x * ‖bandZ S W θ x‖ ≤ B)
    (ha : 0 < a) (hc : 0 < ‖c‖) (h : bandCommonList S c e a L j u)
    (hT : T ≤ 1) (hL : T ≤ L) (hp₀ : 0 < p) (hp₁ : p ≤ 1/2) (hK : 0 ≤ K)
    (hshort : 6*(1+K)*p ≤ T/4) (hsmall : 4*((1+K)*p*‖c‖) ≤ a/16384)
    (hf : (bandAtoms S c e T).Finite)
    (hd : ∀ t ∈ bandSupport S c e T, bandPoint c e t ∈ countInterior S M δ i ∧
      a ≤ cappedRadius S (‖bandPoint c e t‖ / 100) (bandPoint c e t))
    {r : ℝ} (hr : r ∈ bandAtoms S c e L)
    (hy : y ∈ ball 0 (1/4)) (hy' : ‖y‖ ≤ p*‖c‖/a) (hr' : |u r y| ≤ p*‖c‖/a)
    {w : Plane} {b : ℝ} (hw' : ‖w‖ ≤ K*(p*‖c‖/a))
    (hb : 3/4 ≤ b) (hunit : ‖w‖ ^ 2 + b ^ 2 = 1) :
    let x := c + a • (j y + u r y • e)
    let n := j w + b • e
    let s := bandSupport S c e T
    ‖x-c‖ ≤ p*‖c‖ → (bandAtoms S x n T).Finite →
    ∃ f : ℝ → ℝ, Set.InjOn f {t | t ∈ s ∧ |t| ≤ 3*T/4} ∧
      ∀ t ∈ s, |t| ≤ 3*T/4 → f t ∈ bandSupport S x n T ∧ |f t-t| ≤ 6*(1+K)*p ∧
        log (bandMass W c e t) - log (bandMass W x n (f t)) ≤
          16*(B+1)*((1+K)*p*‖c‖)/a := by
  intro x n s hx hf'
  have hx' : 0 < ‖x‖ := by
    linarith only [hc,(abs_le.mp ((abs_norm_sub_norm_le x c).trans hx)).1,
      mul_le_mul_of_nonneg_right hp₁ hc.le]
  have hw₁ : ‖w‖ ≤ 1 := by nlinarith only [hunit,sq_nonneg b]
  obtain ⟨τ,_,hτ⟩ := band_list_hits h hy hw₁ hb hr
  have H (t) (ht : t ∈ s) : t ∈ bandAtoms S c e L := by
    have H' := (mem_band_support hf _).mp ht
    exact ⟨H'.1.trans hL,H'.2⟩
  refine ⟨fun t => a*τ t/‖x‖,?_,?_⟩
  · intro l hl m hm hEq
    have he : τ l = τ m := by
      change a*τ l/‖x‖ = a*τ m/‖x‖ at hEq
      apply mul_left_cancel₀ ha.ne'
      simpa only [div_mul_cancel₀ _ hx'.ne'] using congrArg (· * ‖x‖) hEq
    obtain ⟨_,hz,hl',_⟩ := hτ l (H l hl.1)
    have hm' := (hτ m (H m hm.1)).2.2.1
    rw [← he] at hm'
    exact (h.2.2.2.2.2.2.2 _ hz).injOn (H l hl.1) (H m hm.1) (hl'.symm.trans hm')
  intro t ht ht'
  have ht₀ := H t ht
  obtain ⟨hτ₀,hz,heq,hS,_⟩ := hτ t ht₀
  obtain ⟨hyz,hgap⟩ := band_later_hit h hr ht₀ hy hy' hr' hw' hb hunit hτ₀ hz heq
  have hu := band_later_units ha hc hp₀.le hp₁ hK
    (((mem_band_support hf t).mp ht).1.trans hT) hx hgap
  refine ⟨(mem_band_support hf' _).mpr ⟨?_,?_⟩,hu,?_⟩
  · linarith only [ht',hshort,hu,abs_sub_abs_le_abs_sub (a*τ t/‖x‖) t]
  · change bandPoint x n (a*τ t/‖x‖) ∈ S
    rw [bandPoint,div_mul_cancel₀ _ hx'.ne']
    exact hS
  have hd' := band_later_distance ha h ht₀ hz heq hx'
  refine band_later_weight hs hp hw hreg hθ hB hZ (hd _ ht).1 ha (hd _ ht).2
    (by positivity) hsmall (hd'.trans (ENNReal.ofReal_le_ofReal ?_))
  refine (mul_le_mul_of_nonneg_left hyz (by positivity : 0 ≤ 3*a)).trans_eq ?_
  field_simp

end RemovableSingularityLean.Weights
