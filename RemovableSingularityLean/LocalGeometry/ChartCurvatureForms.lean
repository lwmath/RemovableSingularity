/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartCurvatureBounds
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Ring

/-!
# Comparing normal components of second derivatives

§2. Use the sign convention `A = dn` of the normal chart
calculation. For an ambient bilinear second derivative, the form on the
tangent plane is minus its component along the unit normal. In the new
metric one first adds the connection correction and transports the result
by the chart differential. All norms of bilinear maps are operator norms.
-/

public section

noncomputable section

namespace RemovableSingularityLean.LocalGeometry

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Operator norm with both arguments in the same normed space. Keeping the
space explicit at definition time also works on the varying tangent planes. -/
abbrev bilinearFormNorm {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (T : U →L[ℝ] U →L[ℝ] ℝ) : ℝ := ‖T‖

/-- The signed normal component of an ambient second derivative, restricted
to vectors perpendicular to the normal. -/
@[expose] def normalSecondForm (n : V) (D : V →L[ℝ] V →L[ℝ] V) :
    (ℝ ∙ n)ᗮ →L[ℝ] (ℝ ∙ n)ᗮ →L[ℝ] ℝ :=
  let P := (ℝ ∙ n)ᗮ
  let f := -innerSL ℝ (NormedSpace.normalize n)
  ((ContinuousLinearMap.compL ℝ V V ℝ f) ∘L D).bilinearComp P.subtypeL P.subtypeL

theorem normalSecondForm_apply (n : V) (D : V →L[ℝ] V →L[ℝ] V) (u v : (ℝ ∙ n)ᗮ) :
    normalSecondForm n D u v = -inner ℝ (NormedSpace.normalize n) (D u v) :=
  rfl

/-- Transport the corrected second derivative from coordinates by the
invertible chart differential. -/
@[expose] def transportSecondDerivative (L : E3 →L[ℝ] V)
    (D Γ : E3 →L[ℝ] E3 →L[ℝ] E3) : V →L[ℝ] V →L[ℝ] V :=
  ((ContinuousLinearMap.compL ℝ E3 E3 V L) ∘L (D + Γ)).bilinearComp L.inverse L.inverse

theorem transportSecondDerivative_apply {L : E3 →L[ℝ] V} (hL : L.IsInvertible)
    (D Γ : E3 →L[ℝ] E3 →L[ℝ] E3) (u v : E3) :
    transportSecondDerivative L D Γ (L u) (L v) = L (D u v + Γ u v) := by
  change L (D (L.inverse (L u)) (L.inverse (L v)) +
    Γ (L.inverse (L u)) (L.inverse (L v))) = _
  rw [hL.inverse_apply_self, hL.inverse_apply_self]

private theorem normalSecondForm_add (n : V) (D Γ : V →L[ℝ] V →L[ℝ] V) :
    normalSecondForm n (D + Γ) = normalSecondForm n D + normalSecondForm n Γ := by
  ext u v
  simp only [normalSecondForm_apply, add_apply, inner_add_right, neg_add]

private theorem normalSecondForm_norm_le {n : E3} (hn : ‖n‖ = 1)
    (Γ : E3 →L[ℝ] E3 →L[ℝ] E3) : bilinearFormNorm (normalSecondForm n Γ) ≤ ‖Γ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ (normalSecondForm n Γ) (norm_nonneg Γ) fun u v => ?_
  rw [normalSecondForm_apply, NormedSpace.normalize_eq_self_of_norm_eq_one hn, norm_neg]
  exact (norm_inner_le_norm n (Γ u v)).trans
    (by rw [hn, one_mul]; exact Γ.le_opNorm₂ u v)

section Bounds

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private theorem normalForm_change_bound {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hsm : s ≤ M)
    {E : P →L[ℝ] P →L[ℝ] ℝ} {R : Q →L[ℝ] Q →L[ℝ] ℝ} (J : P → Q)
    (hJ : ∀ u, ‖J u‖ ≤ M * ‖u‖) (h : ∀ u v, E u v = s * R (J u) (J v)) :
    ‖E‖ ≤ M ^ 3 * ‖R‖ := by
  refine E.opNorm_le_bound₂ (mul_nonneg (pow_nonneg hM _) (norm_nonneg R)) ?_
  intro u v
  rw [h u v, norm_mul, Real.norm_eq_abs s, abs_of_nonneg hs]
  calc
    _ ≤ M * (‖R‖ * (M * ‖u‖) * (M * ‖v‖)) :=
      mul_le_mul hsm (R.le_of_opNorm₂_le_of_le le_rfl (hJ u) (hJ v)) (norm_nonneg _)
        hM
    _ = _ := by ring

private theorem normalForm_add_bound {E H : P →L[ℝ] P →L[ℝ] ℝ}
    {M : ℝ} (hh : ‖H‖ ≤ M) :
    1 + ‖E + H‖ ≤ (1 + M) * (1 + ‖E‖) := by
  have hn := (norm_nonneg H).trans hh
  have h := (norm_add_le E H).trans (add_le_add_right hh _)
  linarith only [h, mul_nonneg hn (norm_nonneg E)]

private theorem normalForm_change_add_one {x y m : ℝ} (hm : 0 ≤ m) (hy : 0 ≤ y)
    (h : x ≤ m * y) : 1 + x ≤ (1 + m) * (1 + y) := by
  linarith only [h, hm, hy]

private theorem normalForm_bounds {M s : ℝ} (hM : 0 ≤ M) (hs : 0 < s) (hsm : s ≤ M)
    (hs' : s⁻¹ ≤ M) {E H : P →L[ℝ] P →L[ℝ] ℝ} {R : Q →L[ℝ] Q →L[ℝ] ℝ}
    (hh : ‖H‖ ≤ M) (J : P → Q) (hj : Function.Surjective J)
    (hJ : ∀ u, ‖J u‖ ≤ M * ‖u‖) (hJ' : ∀ u, ‖u‖ ≤ M * ‖J u‖)
    (h : ∀ u v, (E + H) u v = s * R (J u) (J v)) :
    1 + ‖E‖ ≤ (1 + M) * (1 + M ^ 3) * (1 + ‖R‖) ∧
    1 + ‖R‖ ≤ (1 + M) * (1 + M ^ 3) * (1 + ‖E‖) := by
  have ht := normalForm_change_bound hM hs.le hsm J hJ h
  choose I hI using hj
  have hi (u) : ‖I u‖ ≤ M * ‖u‖ := by simpa only [hI] using hJ' (I u)
  have he (u v) : R u v = s⁻¹ * (E + H) (I u) (I v) := by
    rw [h, hI, hI, inv_mul_cancel_left₀ hs.ne']
  have ht' := normalForm_change_bound hM (inv_nonneg.mpr hs.le) hs' I hi he
  constructor
  · have hb := normalForm_add_bound (E := E + H) (H := -H) ((norm_neg H).le.trans hh)
    rw [add_neg_cancel_right E H] at hb
    rw [mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left
      (normalForm_change_add_one (pow_nonneg hM _) (norm_nonneg R) ht) (by positivity))
  · rw [mul_comm (1 + M), mul_assoc]
    exact (normalForm_change_add_one (pow_nonneg hM _) (norm_nonneg (E + H)) ht').trans
      (mul_le_mul_of_nonneg_left (normalForm_add_bound (E := E) hh) (by positivity))

end Bounds

/-- Quantitative comparison under an invertible linear change with a dual
normal map. Only the two lifts and the connection correction need bounds.
The second derivative `D` is unrestricted. -/
theorem normalSecondForm_transport_bounds {L B : E3 →L[ℝ] V} {n : E3}
    {M : ℝ} (hM : 0 ≤ M) (hL : L.IsInvertible)
    (hB : ∀ z v, inner ℝ (B z) (L v) = inner ℝ z v)
    (hl : ‖L‖ ≤ M) (hb : ‖B‖ ≤ M) (hn : ‖n‖ = 1)
    {Γ : E3 →L[ℝ] E3 →L[ℝ] E3} (hΓ : ‖Γ‖ ≤ M) (D : E3 →L[ℝ] E3 →L[ℝ] E3) :
    let E := normalSecondForm n D
    let R := normalSecondForm (B n) (transportSecondDerivative L D Γ)
    let C := (1 + M) * (1 + M ^ 3)
    1 + bilinearFormNorm E ≤ C * (1 + bilinearFormNorm R) ∧
    1 + bilinearFormNorm R ≤ C * (1 + bilinearFormNorm E) := by
  intro E R C
  have hs : 0 < ‖B n‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    have h' := hB n n
    rw [h, inner_zero_left, real_inner_self_eq_norm_sq, hn, one_pow] at h'
    exact zero_ne_one h'
  have hu : ‖B n‖ ≤ M := by simpa only [hn, mul_one] using B.le_of_opNorm_le hb n
  have hd : ‖B n‖⁻¹ ≤ M := by
    rw [inv_le_iff_one_le_mul₀' hs, mul_comm]
    have hh := norm_le_mul_of_inner_eq_sq hM
      ((hB n n).trans (real_inner_self_eq_norm_sq n)) (L.le_of_opNorm_le hl n)
    simpa only [hn] using hh
  let P := (ℝ ∙ n)ᗮ
  let Q := (ℝ ∙ B n)ᗮ
  have ht (u : E3) : L u ∈ Q ↔ u ∈ P := by
    simp only [P, Q, Submodule.mem_orthogonal_singleton_iff_inner_right, hB]
  let J : P → Q := fun u => ⟨L u, (ht _).mpr u.property⟩
  have hj : Function.Surjective J := by
    intro w
    have hw := hL.self_apply_inverse (w : V)
    exact ⟨⟨L.inverse w, (ht _).mp (hw.symm ▸ w.property)⟩, Subtype.ext hw⟩
  have hJ (u : P) : ‖J u‖ ≤ M * ‖u‖ := L.le_of_opNorm_le hl u
  have hJ' (u : P) : ‖u‖ ≤ M * ‖J u‖ :=
    norm_le_mul_of_inner_eq_sq hM (w := (u : E3)) (a := L u) (b := B u)
      ((real_inner_comm (B u) (L u)).trans ((hB u u).trans (real_inner_self_eq_norm_sq _)))
      (B.le_of_opNorm_le hb u)
  refine normalForm_bounds (E := E) (R := R) hM hs hu hd
    ((normalSecondForm_norm_le hn Γ).trans hΓ) J hj hJ hJ' ?_
  intro u v
  unfold E R
  rw [← normalSecondForm_add, normalSecondForm_apply, normalSecondForm_apply,
    NormedSpace.normalize_eq_self_of_norm_eq_one hn]
  change -inner ℝ n ((D + Γ) u v) =
    ‖B n‖ * -inner ℝ (NormedSpace.normalize (B n))
      (transportSecondDerivative L D Γ (L u) (L v))
  rw [transportSecondDerivative_apply hL, mul_neg,
    ← real_inner_smul_left, NormedSpace.norm_smul_normalize, hB]
  rfl

end RemovableSingularityLean.LocalGeometry
