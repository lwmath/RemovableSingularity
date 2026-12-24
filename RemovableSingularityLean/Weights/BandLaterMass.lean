/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLaterHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distances and masses at corresponding intersections

§6. Use a short graph segment and the logarithmic
gradient estimate on the previous domain.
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

theorem band_later_weight {x z : E3} {M θ B d H : ℝ} {δ : ℕ → ℝ} {i : ℕ} {W : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hw : ∀ x ∈ countDomain S M δ i, 0 < W x)
    (hreg : bandRegular E3 S (countDomain S M δ i) W) (hθ : |θ| ≤ 1) (hB : 0 ≤ B)
    (hZ : ∀ x ∈ countDomain S M δ i, relativeCurvatureRadius S x * ‖bandZ S W θ x‖ ≤ B)
    (hx : x ∈ countInterior S M δ i)
    (hd : 0 < d) (hd' : d ≤ cappedRadius S (‖x‖ / 100) x)
    (hH : 0 < H) (hsmall : 4*H ≤ d/16384)
    (hh : intrinsicEDist S x z ≤ ENNReal.ofReal (3*H)) :
    log (W x) - log (W z) ≤ 16*(B+1)*H/d := by
  let K : ℝ≥0 := ⟨4*(B+1)/d,by positivity⟩
  have hK : 0 < (K : ℝ) := by change 0 < 4*(B+1)/d; positivity
  have h : dist (log (W x)) (log (W z)) ≤ (K : ℝ) * (4*H) := by
    refine band_path_lip (f := fun z => log (W z)) (by positivity)
      (hh.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))) ?_
    intro z hz hz'
    obtain ⟨ha,hb⟩ := band_interior_ball hs hp hx hz
      (hz'.trans_le (ENNReal.ofReal_le_ofReal (hsmall.trans (by linarith only [hd']))))
    apply band_log_lip hs ha (hw z ha) hreg hθ (hZ z ha)
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (show d/2 ≤ cappedRadius S (‖z‖ / 100) z by linarith only [hd',hb]) hK.le)
    change B + 1 < d / 2 * (4 * (B+1) / d)
    field_simp
    linarith
  rw [Real.dist_eq] at h
  refine ((le_abs_self _).trans h).trans_eq ?_
  change 4*(B+1)/d * (4*H) = _
  ring

theorem band_later_distance (ha : 0 < a) (h : bandCommonList S c e a L j u)
    {r t : ℝ} (ht : t ∈ bandAtoms S c e L)
    {w : Plane} {b τ : ℝ} (hz : y + τ • w ∈ ball 0 1)
    (heq : u r y + τ*b = u t (y + τ • w)) :
    let x := c + a • (j y + u r y • e)
    let n := j w + b • e
    0 < ‖x‖ →
    intrinsicEDist S (bandPoint c e t) (bandPoint x n (a*τ/‖x‖)) ≤
      ENNReal.ofReal (3*a*‖y + τ • w‖) := by
  intro x n hx
  let g := fun z => c + a • (j z + u t z • e)
  obtain ⟨hv,ht₀,_,_⟩ := h.2.2.2.2.2.2.1 t ht
  have h₀ : g 0 = bandPoint c e t := by
    unfold g bandPoint
    rw [ht₀,map_zero,zero_add,← mul_smul,mul_div_cancel₀ _ ha.ne']
  have h₁ : g (y + τ • w) = bandPoint x n (a*τ/‖x‖) := by
    unfold g bandPoint
    rw [div_mul_cancel₀ _ hx.ne']
    unfold x n
    rw [mul_smul a τ,add_assoc,← smul_add,smul_add τ,add_add_add_comm,
      ← map_smul,← map_add,← mul_smul,← add_smul,heq]
  obtain ⟨X,hx₀,hx₁,hX,hD,hv'⟩ := band_graph_segment h.1 ha hv le_rfl
    (mem_ball_self zero_lt_one) hz
  have hS : MapsTo X (Icc 0 1) S := by
    intro t ht
    obtain ⟨z,hz',hz''⟩ := hX ht
    rw [← hz'']
    exact (hv.2.2 z hz').1
  have H := band_path_distance hS hD (by positivity : 0 ≤ 3*a*dist (0:Plane) (y + τ • w)) hv'
  rw [hx₀,hx₁,dist_zero_left] at H
  rw [← h₀,← h₁]
  exact H


theorem band_later_units {x : E3} {p t τ K : ℝ} (ha : 0 < a) (hc : 0 < ‖c‖)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hK : 0 ≤ K) (ht : |t| ≤ 1)
    (hx : ‖x-c‖ ≤ p*‖c‖) (hτ : |τ - t*‖c‖/a| ≤ 2*(1+K)*(p*‖c‖/a)) :
    |a*τ/‖x‖ - t| ≤ 6*(1+K)*p := by
  have H := (abs_norm_sub_norm_le x c).trans hx
  have hl : ‖c‖/2 ≤ ‖x‖ := by
    linarith only [(abs_le.mp H).1,mul_le_mul_of_nonneg_right hp' hc.le]
  have hx' := (half_pos hc).trans_le hl
  have h₀ : |a*τ - t*‖c‖| ≤ 2*(1+K)*p*‖c‖ := by
    have H' := mul_le_mul_of_nonneg_left hτ ha.le
    rw [show a*|τ - t*‖c‖/a| = |a*(τ - t*‖c‖/a)| by rw [abs_mul,abs_of_pos ha],
      mul_sub,mul_div_cancel₀ _ ha.ne'] at H'
    exact H'.trans_eq (by field_simp)
  have h₁ : |t*‖x‖ - t*‖c‖| ≤ p*‖c‖ := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans H
  rw [div_sub' hx'.ne',mul_comm ‖x‖,abs_div,abs_of_pos hx',div_le_iff₀ hx']
  refine (abs_sub_le _ (t*‖c‖) _).trans ?_
  rw [abs_sub_comm (t*‖c‖)]
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 6*(1+K)*p),show 0 ≤ K*p*‖c‖ by positivity]

end RemovableSingularityLean.Weights
