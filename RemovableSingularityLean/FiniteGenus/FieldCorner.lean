/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.FieldBoundary
public import RemovableSingularityLean.FiniteGenus.Superlevel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Outward directions at the edges of a signed cut

§3. A single test vector pairs positively with both conormals
throughout a relative neighborhood of a corner. Thus every nontrivial
nonnegative combination, including the conormal of a rounded edge,
is nonzero and cannot point directly against the projected field.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {p x : E3} {u : E3 → ℝ} {R t : ℝ}

local notation "r" => (fun y : E3 => dist y p)

theorem cutField_neg_height (hs : embedded_surface S) (u : E3 → ℝ) :
    cutField hs (-u) 1 = cutField hs u (-1) := by
  ext x : 1
  simp [cutField, gradient, fderiv_neg, normalize_neg]

private theorem gradient_ne_of_eval {v : E3} (h : fderiv ℝ u x v ≠ 0) :
    gradient u x ≠ 0 := by
  intro he
  apply h
  rw [← inner_gradient_left, he, inner_zero_left]

/-- At the regular level the field is nonzero, tangent to the surface,
normal to the level and points to the side of smaller height. -/
theorem cutField_outward (hs : embedded_surface S) (ht : regular_height S p R u t)
    (hx : x ∈ S ∩ closedBall p R) (he : u x = t)
    {f : E3 → ℝ} (hf : defines_surface_at 2 f S x) :
    let X := cutField hs u 1 x
    X ≠ 0 ∧ fderiv ℝ f x X = 0 ∧ fderiv ℝ u x X < 0 ∧
      ∀ v, fderiv ℝ f x v = 0 → fderiv ℝ u x v = 0 → ⟪X, v⟫ = 0 := by
  intro X
  have hn : X ≠ 0 := by
    intro hz
    obtain ⟨_, g, hg, hz'⟩ := (cutField_zero_iff (u := u) hs hx one_ne_zero).mp hz
    obtain ⟨v, hv, hne, _⟩ := ht _ hx he g hg
    exact hne (hz' _ hv)
  have hX : fderiv ℝ f x X = 0 := cutField_tangent hs hx.1 hf
  refine ⟨hn, hX, ?_, fun v hv hu => ?_⟩
  · have hh : 0 < ⟪X, X⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
    rw [show ⟪X, X⟫ = _ from cutField_inner (u := u) (ε := 1) hs hx.1 hf hX,
      neg_one_mul, neg_pos] at hh
    exact neg_of_mul_neg_right hh (inv_nonneg.mpr (norm_nonneg _))
  · rw [show ⟪X, v⟫ = _ from cutField_inner (u := u) (ε := 1) hs hx.1 hf hv, hu,
      mul_zero, mul_zero]

/-- The normalized ambient gradient of the distance is C¹ at the rim.
Its projection onto the tangent plane does not vanish there. -/
theorem rim_radial_regular (hs : embedded_surface S) (hR : 0 < R)
    (hr : regular_radius S p R) (hx : x ∈ S) (hd : dist x p = R) :
    ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient r) x ∧
      cutField hs r (-1) x ≠ 0 := by
  have hc : ContDiffAt ℝ 2 r x := contDiffAt_id.dist ℝ contDiffAt_const
    (dist_pos.mp (hd.symm ▸ hR))
  obtain ⟨f, hf⟩ := hs _ hx
  obtain ⟨v, _, hne⟩ := hr _ hx hd f hf
  have hn := gradient_ne_of_eval hne
  have hg : ContDiffAt ℝ 1 (gradient r) x :=
    (toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hc.fderiv_right (m := 1) (by norm_num))
  refine ⟨(((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id).comp x hg,
    fun hz => ?_⟩
  have hx' : x ∈ S ∩ closedBall p R := ⟨hx, mem_closedBall.mpr hd.le⟩
  obtain ⟨_, g, hg, hz'⟩ := (cutField_zero_iff (u := r) hs hx' (neg_ne_zero.mpr one_ne_zero)).mp hz
  obtain ⟨w, hw, hw'⟩ := hr _ hx hd g hg
  exact hw' (hz' _ hw)

/-- This witness works for both faces and uniformly for all positive
combinations of their conormals. The two derivatives at the corner
are prescribed using regularity of the restriction to the rim. -/
theorem corner_common_direction (hs : embedded_surface S) (hR : 0 < R)
    (hr : regular_radius S p R) (ht : regular_height S p R u t)
    (hx : x ∈ S) (hd : dist x p = R) (he : u x = t)
    (hN : ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x) :
    ∃ w : E3, ∀ᶠ y in 𝓝[S] x,
      0 < ⟪cutField hs u 1 y, w⟫ ∧ 0 < ⟪cutField hs r (-1) y, w⟫ := by
  obtain ⟨f, hf⟩ := hs _ hx
  obtain ⟨v, hv, hv'⟩ := hr _ hx hd f hf
  obtain ⟨z, hz, hz', hzr⟩ := ht _ ⟨hx, mem_closedBall.mpr hd.le⟩ he f hf
  have h := transverse_corner_coordinates
    (transverse_coordinates (strict_surface_equation hf).2 hv hv') hz (hzr hd) hz'
  obtain ⟨w, hw⟩ := h (0, 1, -1)
  have hwf : fderiv ℝ f x w = 0 := congrArg Prod.fst hw
  have hwr : fderiv ℝ r x w = 1 := congrArg (fun z => z.2.1) hw
  have hwu : fderiv ℝ u x w = -1 := congrArg (fun z => z.2.2) hw
  have hu : 0 < ⟪cutField hs u 1 x, w⟫ := by
    rw [cutField_inner hs hx hf hwf, hwu, mul_neg_one, neg_one_mul, neg_neg]
    exact inv_pos.mpr (norm_pos_iff.mpr (gradient_ne_of_eval hz'))
  have hb : 0 < ⟪cutField hs r (-1) x, w⟫ := by
    rw [cutField_inner hs hx hf hwf, hwr, mul_one, neg_neg, one_mul]
    exact inv_pos.mpr (norm_pos_iff.mpr (gradient_ne_of_eval hv'))
  have h₁ := cutField_contDiffWithinAt (ε := 1) hs hx hN
  have h₂ := cutField_contDiffWithinAt (ε := -1) hs hx (rim_radial_regular hs hR hr hx hd).1
  refine ⟨w, ?_⟩
  exact ((h₁.continuousWithinAt.inner (𝕜 := ℝ) (continuousWithinAt_const (b := w))).eventually
    (lt_mem_nhds hu)).and
    ((h₂.continuousWithinAt.inner (𝕜 := ℝ) (continuousWithinAt_const (b := w))).eventually (lt_mem_nhds hb))

private theorem normalize_pair_pos {v w : E3} (h : 0 < ⟪v, w⟫) :
    0 < ⟪NormedSpace.normalize v, w⟫ := by
  have hn : v ≠ 0 := by
    intro he
    rw [he, inner_zero_left] at h
    exact lt_irrefl _ h
  rw [NormedSpace.normalize, real_inner_smul_left]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) h

/-- No outward normal obtained by rounding within the positive cone
can give a new inward point, even when one coefficient vanishes. -/
theorem corner_avoids_inward (hs : embedded_surface S) (hR : 0 < R)
    (hr : regular_radius S p R) (ht : regular_height S p R u t)
    (hx : x ∈ S) (hd : dist x p = R) (he : u x = t)
    (hN : ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x) :
    ∀ᶠ y in 𝓝[S] x, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
      let X := cutField hs u 1 y
      let F := a • X + b • cutField hs r (-1) y
      X ≠ 0 ∧ F ≠ 0 ∧ NormedSpace.normalize X ≠ -NormedSpace.normalize F := by
  obtain ⟨w, hw⟩ := corner_common_direction hs hR hr ht hx hd he hN
  filter_upwards [hw] with y hy a b ha hb hab X F
  have hX : 0 < ⟪X, w⟫ := hy.1
  have hF : 0 < ⟪F, w⟫ := by
    unfold F
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_add] at hab
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hX.le) (mul_pos hab hy.2)
    · exact add_pos_of_pos_of_nonneg (mul_pos h hX) (mul_nonneg hb hy.2.le)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, inner_zero_left] at hX
    exact lt_irrefl _ hX
  · rw [h, inner_zero_left] at hF
    exact lt_irrefl _ hF
  · have hh := normalize_pair_pos hX
    rw [h, inner_neg_left] at hh
    exact (neg_nonpos.mpr (normalize_pair_pos hF).le).not_gt hh

end RemovableSingularityLean.FiniteGenus
