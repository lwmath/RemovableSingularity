/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentFieldEnergy
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Size of the projected field and its second moment

§7. The nonnegative label weights have total mass at
most one, so their first and second moments obey the same bound as
the individual hit fields. The projection preserves the tensor.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set LocalGeometry OneSidedCurvature InnerProductSpace OrderedLine MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff

variable {S : Set E3} {x z : E3} {p q n : E3 → E3} {M θ T L : ℝ} {δ : ℕ → ℝ} {i : ℕ}
  {s r : Finset ℝ} {a : ℝ → E3 → ℝ} {e : ℝ → ℝ}
  {W : E3 → ℝ} {κ : ℝ → ℝ} {Y₀ : E3 → E3}

private theorem band_curl_scale_sums {d C K : ℝ} (hd : 0 ≤ d) (hC : 0 ≤ C) (hK : 0 ≤ K)
    {w : ℝ → ℝ} {Y : ℝ → E3} {P : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hw : ∀ y ∈ s, 0 ≤ w y) (hm : ∑ y ∈ s, w y ≤ 1) (hP : ‖P‖ ≤ K)
    (hy : ∀ y ∈ s, d * ‖Y y‖ ≤ C) :
    d * ‖∑ y ∈ s, w y • Y y‖ ≤ C ∧
    d^2 * (∑ y ∈ s, w y * P (Y y) (Y y)) ≤ K*C^2 := by
  constructor
  · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hd).trans ?_
    rw [Finset.mul_sum]
    refine le_trans (b := ∑ y ∈ s, w y * C) (Finset.sum_le_sum ?_) ?_
    · intro y h
      rw [norm_smul,Real.norm_of_nonneg (hw y h),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hy y h) (hw y h)
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hC hm
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ y ∈ s, w y * (K*C^2)) (Finset.sum_le_sum ?_) ?_
  · intro y h
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hw y h)
    have h₁ := (P (Y y)).le_of_opNorm_le (P.le_of_opNorm_le hP (Y y)) (Y y)
    rw [Real.norm_eq_abs] at h₁
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₁) (sq_nonneg d)).trans ?_
    rw [show d^2 * (K * ‖Y y‖ * ‖Y y‖) = K * (d*‖Y y‖)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hy y h) 2) hK
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity) hm

theorem band_curl_scale_size {F : E3 → E3 → ℝ} {d C K : ℝ}
    (hf : bandFrame S M δ i x p n s a) (hx : 0 < ‖x‖)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hk : Continuous κ) (hi : Integrable κ) (hs : Function.support κ ⊆ Iic L)
    (hone : ∫ t, κ t = 1) (hθ : 0 < θ) (ht : 0 < T) (hn : ∀ t, 0 ≤ κ t)
    (hd : 0 ≤ d) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    let ν := gapBaseNormal S x x
    let P := joP F (x,ν)
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let m := fun y => bandMass W (p x) (n x) (a y x)
    let av := fun B : ℝ → ℝ => ∫ u, bandA κ θ s 0 (fun y => a y x) m T B u ∂biasMeasure
    let H := av (fun y => P (Y y) (Y y))
    let α := av (fun _ => 1)
    let V := svProj ν (Y₀ x)
    ContDiffAt ℝ 3 (Function.uncurry F) (x,ν) →
    (∀ z (t : ℝ), F x (t • z) = |t| * F x z) → ‖ν‖ = 1 →
    ‖P‖ ≤ K → (∀ v, ⟪ν,v⟫ = 0 → 0 ≤ P v v) →
    (∀ y ∈ s, y ≠ 0 → d * ‖Y y‖ ≤ C) →
    Y₀ x = (∫ u, bandA κ θ s 0 (fun y => a y x) m T Y u ∂biasMeasure) →
    d * ‖V‖ ≤ C ∧ d^2 * H ≤ K*C^2 ∧ P V V ≤ H ∧ 0 ≤ H ∧ 0 ≤ α ∧ α ≤ 1 := by
  intro ν P Y m av H α V hF hh hν hP hp hy he
  let w := fun y => bandLabelAverage s W p n a κ θ T y x
  let I := s.filter (fun y => y ≠ 0)
  obtain ⟨hc,hm⟩ := band_label_mass hf hw hk hi hs hone hθ ht hn
  have hw' (y) (h : y ∈ I) : 0 ≤ w y :=
    hc y (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  obtain ⟨h₁,h₂⟩ := band_curl_scale_sums (s := I) (Y := Y) hd hC hK hw' hm hP
    (fun y h => hy y (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
  have he' : (∑ y ∈ I, w y • Y y) = Y₀ x :=
    (band_label_sum hf hw hk hi hs hone hθ ht hn Y).trans he.symm
  have hH : (∑ y ∈ I, w y * P (Y y) (Y y)) = H :=
    band_label_sum hf hw hk hi hs hone hθ ht hn (fun y => P (Y y) (Y y))
  have ha : α = ∑ y ∈ I, w y := by
    have h := band_label_sum hf hw hk hi hs hone hθ ht hn (fun _ => (1:ℝ))
    simp only [smul_eq_mul,mul_one] at h
    exact h.symm
  have hb : P V V ≤ H := by
    have h := band_moment_field_energy (F := F) hf hx hw hk hi hs hone hθ ht hn
      (C := 0) (U := 0) (q := 0) hx le_rfl (by simp) le_rfl 0 (‖x‖⁻¹ • V)
      hF hh hν hp (by rw [smul_inv_smul₀ hx.ne']; exact congrArg (svProj ν) he)
    have h' : P (‖x‖ • ‖x‖⁻¹ • V) (‖x‖ • ‖x‖⁻¹ • V) ≤ (‖x‖ / ‖x‖)^2 * H := h.2.1
    rwa [smul_inv_smul₀ hx.ne',div_self hx.ne',one_pow,one_mul] at h'
  rw [he'] at h₁
  rw [hH] at h₂
  rw [ha]
  exact ⟨(mul_le_mul_of_nonneg_left (tube_proj_le hν _) hd).trans h₁,h₂,hb,
    (hp V (tube_proj_tangent hν _)).trans hb,Finset.sum_nonneg hw',hm⟩

end RemovableSingularityLean.Weights
