/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.FlowJacobiLimit

/-!
# From a parallel frame to coordinate variations

§2. Compare spatial differentials in operator norm by
testing every unit variation of the initial data. The conversion
from a Jacobi pair to position and velocity is a linear map.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric
open scoped Topology

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {T t K b C : ℝ}

/-- A differential expressed via a Jacobi pair is controlled by the
initial and terminal coordinate bounds and the curvature operator. -/
theorem norm_le_of_jacobi_coordinates {D : E →L[ℝ] E} {Q : (F × F) →L[ℝ] E}
    {A : ℝ → F →L[ℝ] F} (hK : 1 ≤ K) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (ht : t ∈ Icc (-T) T) (hQ : ‖Q‖ ≤ C) (hA : ∀ s ∈ Icc (-T) T, ‖A s‖ ≤ K)
    (hD : ∀ v : E, ‖v‖ = 1 → ∃ X Y : ℝ → F,
      (∀ s ∈ Icc (-T) T, HasDerivAt X (Y s) s) ∧
      (∀ s ∈ Icc (-T) T, HasDerivAt Y (-(A s) (X s)) s) ∧
      ‖(X 0, Y 0)‖ ≤ b ∧ D v = Q (X t, Y t)) :
    ‖D‖ ≤ C * (b * Real.exp (K * T)) := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm
    (mul_nonneg hC (mul_nonneg hb (Real.exp_pos _).le)) ?_
  intro v hv
  obtain ⟨X, Y, hx, hy, h0, he⟩ := hD v hv
  rw [he]
  refine (Q.le_opNorm _).trans (mul_le_mul hQ ?_ (norm_nonneg _) hC)
  exact (norm_jacobi_pair_le hK hA hx hy h0 ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (zero_le_one.trans hK))) hb)

/-- Uniform operator norm convergence in time and initial point follows from convergence
of the Jacobi pairs for unit directions and of the coordinate changes. -/
theorem tendstoUniformlyOn_of_jacobi_coordinates
    {l : Filter ι} {S : Set E} {D : ι → ℝ → E → E →L[ℝ] E} {L : ℝ → E → E →L[ℝ] E}
    {Q : ι → ℝ → E → (F × F) →L[ℝ] E} {R : ℝ → E → (F × F) →L[ℝ] E}
    {Z : ι → (E × E) → ℝ → F × F} {J : (E × E) → ℝ → F × F}
    (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hQ : ∀ i, ∀ t ∈ Icc (-T) T, ∀ x ∈ S, ‖Q i t x‖ ≤ C)
    (hJ : ∀ t ∈ Icc (-T) T, ∀ x ∈ S, ∀ v : E, ‖v‖ = 1 → ‖J (x, v) t‖ ≤ b)
    (hD : ∀ i, ∀ t ∈ Icc (-T) T, ∀ x ∈ S, ∀ v : E, ‖v‖ = 1 → D i t x v = Q i t x (Z i (x, v) t))
    (hL : ∀ t ∈ Icc (-T) T, ∀ x ∈ S, ∀ v : E, ‖v‖ = 1 → L t x v = R t x (J (x, v) t))
    (hQR : TendstoUniformlyOn (fun i => Function.uncurry (Q i)) (Function.uncurry R) l
      (Icc (-T) T ×ˢ S))
    (hZ : TendstoUniformlyOn (fun i p => Z i p.1 p.2) (fun p => J p.1 p.2) l
      ((S ×ˢ sphere (0 : E) 1) ×ˢ Icc (-T) T)) :
    TendstoUniformlyOn (fun i => Function.uncurry (D i)) (Function.uncurry L) l
      (Icc (-T) T ×ˢ S) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let d := ε / (b + C + 1)
  have hd : 0 < d := div_pos hε (by positivity)
  have hsmall : d * b + C * d < ε := by
    rw [mul_comm C, ← mul_add]
    exact (mul_lt_mul_of_pos_left (lt_add_one _) hd).trans_eq (div_mul_cancel₀ _ (by positivity))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hQR d hd,
    Metric.tendstoUniformlyOn_iff.mp hZ d hd] with i hi hz
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  change dist (L t x) (D i t x) < ε
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm
    (add_nonneg (mul_nonneg hd.le hb) (mul_nonneg hC hd.le)) ?_) hsmall
  intro v hv
  have hv' : v ∈ sphere (0 : E) 1 := by simpa only [mem_sphere, dist_zero_right] using hv
  have h₁ : dist (R t x) (Q i t x) < d := hi (t, x) ⟨ht, hx⟩
  have h₂ := hz ((x, v), t) ⟨⟨hx, hv'⟩, ht⟩
  rw [dist_eq_norm] at h₁ h₂
  rw [sub_apply, hD i t ht x hx v hv, hL t ht x hx v hv,
    ← sub_add_sub_cancel _ (Q i t x (J (x, v) t)) _, ← sub_apply, ← map_sub]
  exact (norm_add_le _ _).trans (add_le_add
    (((R t x - Q i t x).le_opNorm _).trans (mul_le_mul h₁.le (hJ t ht x hx v hv) (norm_nonneg _) hd.le))
    (((Q i t x).le_opNorm _).trans (mul_le_mul (hQ i t ht x hx) h₂.le (norm_nonneg _) hC)))

end RemovableSingularityLean.LocalGeometry
