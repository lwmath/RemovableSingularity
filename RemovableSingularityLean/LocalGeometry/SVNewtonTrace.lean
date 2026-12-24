/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOTranslateTrace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Invariant contractions in the Newton tensor flux

§2. Convert all contractions computed in reciprocal
coordinates to traces in an orthonormal tangent frame.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

/-- Coordinate contractions with one or two copies of the symmetric
shape operator. -/
theorem sv_newton_trace {n : E3} {T Y f : Fin 2 → E3} {A : E3 →L[ℝ] E3}
    (hn : ‖n‖ = 1) (ht : ∀ i, ⟪n, T i⟫ = 0) (hy : ∀ i, ⟪n, Y i⟫ = 0)
    (hd : ∀ i j, ⟪Y i, T j⟫ = if i = j then 1 else 0)
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪n, f i⟫ = 0)
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hz : A n = 0)
    (ρ p : ℝ) (dp : Fin 2 → ℝ) (B : E3 →L[ℝ] ℝ) (dB : E3 →L[ℝ] E3 →L[ℝ] ℝ) :
    let M := fun i j => ⟪Y i, A (T j)⟫
    let V := fun i j => dB (T i) (Y j)
    let H := ∑ i, ⟪f i, A (f i)⟫
    let g := ∑ i, dp i • Y i
    ρ * ((∑ i, M i i) * (∑ i, dp i * B (Y i)) - (∑ i, dp i * ∑ j, M i j * B (Y j)) +
      p * ((∑ i, M i i) * (∑ i, V i i) - (∑ i, ∑ j, M i j * V i j) -
        ((∑ i, M i i) ^ 2 - ∑ i, ∑ j, M j i * M i j) * B n)) =
      ρ * (H * B g - B (A g) + p * (H * (∑ i, dB (f i) (f i)) -
        (∑ i, dB (f i) (A (f i))) - (H ^ 2 - ∑ i, ‖A (f i)‖ ^ 2) * B n)) := by
  intro M V H g
  let I : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
  have ha (v) : ⟪n, A v⟫ = 0 := by rw [← hA, hz, inner_zero_left]
  have hswap (i j) : ⟪T i, Y j⟫ = if i = j then 1 else 0 := by
    rw [real_inner_comm]
    simpa only [eq_comm] using hd j i
  have hex (i) : ∑ j, M i j • Y j = A (Y i) := by
    have hm (j) : M i j = ⟪T j, A (Y i)⟫ := by
      unfold M
      rw [← hA, real_inner_comm]
    simp only [hm, jo_dual_expand hn hy ht hswap, ha, zero_smul, sub_zero]
  have ha' (i) (L : E3 →L[ℝ] ℝ) : ∑ j, M i j * L (Y j) = L (A (Y i)) := by
    rw [← hex, map_sum]
    simp only [map_smul, smul_eq_mul]
  have h1 : (∑ i, M i i) = H := jo_dual_shape hn ht hy hd hf htf I A
  have h2 : (∑ i, ∑ j, M j i * M i j) = ∑ i, ‖A (f i)‖ ^ 2 := by
    have hI (v z : E3) : I v z = ⟪v, z⟫ := rfl
    simpa only [M, hI, real_inner_self_eq_norm_sq] using
      jo_dual_square hn ht hy hd hf htf hA hz I
  have h3 : (∑ i, V i i) = ∑ i, dB (f i) (f i) := jo_dual_trace hn ht hy hd hf htf dB
  have h4 : (∑ i, ∑ j, M i j * V i j) = ∑ i, dB (f i) (A (f i)) := by
    unfold V
    simp only [ha']
    exact jo_dual_shape hn ht hy hd hf htf (dB.flip.comp A) (ContinuousLinearMap.id ℝ E3)
  rw [h1, h2, h3, h4]
  simp only [ha', g, map_sum, map_smul, smul_eq_mul]

end RemovableSingularityLean.LocalGeometry
