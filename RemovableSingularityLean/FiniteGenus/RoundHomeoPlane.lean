/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RoundCut
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Rounding in the plane of the two margins

§3. Keep the difference of the two margins fixed. Along each such
line, scale the positive deficit of their minimum below δ. The scale is
chosen so that the edge of the quadrant maps to the circular arc. The
resulting homeomorphism of the whole plane is the identity whenever the
margin difference is at least δ in absolute value.
-/

public section

open Set Metric Filter Topology

namespace RemovableSingularityLean.FiniteGenus

local notation "Pair" => ℝ × ℝ

variable {δ d : ℝ} {p : Pair}

private noncomputable def reach (δ d : ℝ) : ℝ :=
  (min d δ + Real.sqrt (2 * δ ^ 2 - min d δ ^ 2)) / 2

private theorem reach_far (hδ : 0 < δ) (hd : δ ≤ d) : reach δ d = δ := by
  rw [reach, min_eq_right hd, show 2 * δ ^ 2 - δ ^ 2 = δ ^ 2 by ring, Real.sqrt_sq hδ.le]
  ring

private theorem reach_near (hδ : 0 < δ) (hd : 0 ≤ d) (hd' : d ≤ δ) :
    0 < reach δ d ∧ d ≤ reach δ d ∧ reach δ d ≤ δ ∧
      reach δ d ^ 2 + (reach δ d - d) ^ 2 = δ ^ 2 := by
  unfold reach
  rw [min_eq_left hd']
  have hs : d ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hd hd' 2
  have hn : 0 < 2 * δ ^ 2 - d ^ 2 := by linarith only [hs, sq_pos_of_pos hδ]
  let r := Real.sqrt (2 * δ ^ 2 - d ^ 2)
  have he : r ^ 2 = 2 * δ ^ 2 - d ^ 2 := Real.sq_sqrt hn.le
  have hr : 0 < r := Real.sqrt_pos.mpr hn
  have h₁ : d ≤ r := le_of_sq_le_sq (by linarith only [he, hs]) hr.le
  have h₂ : r ≤ 2 * δ - d :=
    le_of_sq_le_sq (by linarith only [he, sq_nonneg (δ - d)]) (by linarith)
  exact ⟨by linarith only [hd, hr], by linarith only [h₁], by linarith only [h₂],
    by linarith only [he]⟩

private theorem reach_spec (hδ : 0 < δ) (hd : 0 ≤ d) :
    0 < reach δ d ∧ reach δ d ≤ δ ∧
      reach δ d ^ 2 + max (reach δ d - d) 0 ^ 2 = δ ^ 2 := by
  rcases le_total d δ with h | h
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := reach_near hδ hd h
    rw [max_eq_left (sub_nonneg.mpr h₂)]
    exact ⟨h₁, h₃, h₄⟩
  · rw [reach_far hδ h, max_eq_right (sub_nonpos.mpr h)]
    simp [hδ]

private noncomputable def shift (p : Pair) (s : ℝ) : Pair := (p.1 + s, p.2 + s)

private noncomputable def deficit (δ : ℝ) (p : Pair) : ℝ :=
  max (δ - min p.1 p.2) 0

private noncomputable def scaleDeficit (δ : ℝ) (f : ℝ → ℝ) (p : Pair) : Pair :=
  shift p ((1 - f |p.1 - p.2|) * deficit δ p)

private theorem difference_scale (δ : ℝ) (f : ℝ → ℝ) (p : Pair) :
    (scaleDeficit δ f p).1 - (scaleDeficit δ f p).2 = p.1 - p.2 :=
  add_sub_add_right_eq_sub _ _ _

private theorem deficit_scale {f : ℝ → ℝ} (hf : 0 < f |p.1 - p.2|) :
    deficit δ (scaleDeficit δ f p) = f |p.1 - p.2| * deficit δ p := by
  simp only [scaleDeficit, shift, deficit, min_add_add_right]
  rcases le_total δ (min p.1 p.2) with h | h
  · simp [max_eq_right (sub_nonpos.mpr h)]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    rw [show δ - (min p.1 p.2 + (1 - f |p.1 - p.2|) * (δ - min p.1 p.2)) =
        f |p.1 - p.2| * (δ - min p.1 p.2) by ring]
    exact max_eq_left (mul_nonneg hf.le (sub_nonneg.mpr h))

private theorem scale_inverse {f g : ℝ → ℝ} (hf : ∀ d, 0 ≤ d → 0 < f d)
    (hg : ∀ d, 0 ≤ d → g d * f d = 1) (p : Pair) :
    scaleDeficit δ g (scaleDeficit δ f p) = p := by
  let d := |p.1 - p.2|
  have he : (1 - g d) * (f d * deficit δ p) = -((1 - f d) * deficit δ p) := by
    rw [← mul_assoc, sub_mul, one_mul, hg _ (abs_nonneg _)]
    ring
  change shift (scaleDeficit δ f p) ((1 - g |(scaleDeficit δ f p).1 - (scaleDeficit δ f p).2|) *
    deficit δ (scaleDeficit δ f p)) = _
  rw [difference_scale, deficit_scale (hf _ (abs_nonneg _)), he]
  exact Prod.ext (add_neg_cancel_right _ _) (add_neg_cancel_right _ _)

private theorem continuous_scale {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (scaleDeficit δ f) := by
  unfold scaleDeficit shift deficit
  fun_prop

private theorem scale_small (hδ : 0 < δ) {f : ℝ → ℝ} (hf : ∀ d, δ ≤ d → f d = 1)
    (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (hne : scaleDeficit δ f p ≠ p) :
    ‖p‖ < 2 * δ := by
  have hd : |p.1 - p.2| < δ := by
    by_contra! h
    exact hne (by simp [scaleDeficit, shift, hf _ h])
  have hm : min p.1 p.2 < δ := by
    by_contra! h
    exact hne (by simp [scaleDeficit, shift, deficit, max_eq_right (sub_nonpos.mpr h)])
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp.1,
    abs_of_nonneg hp.2, max_lt_iff]
  obtain ⟨hl, hr⟩ := abs_lt.mp hd
  rcases min_lt_iff.mp hm with h | h <;> constructor <;> linarith

private theorem second_deficit {a b : ℝ} (h : a ≤ b) :
    max (max (δ - a) 0 - (b - a)) 0 = max (δ - b) 0 := by
  rcases le_total a δ with ha | ha
  · rw [max_eq_left (sub_nonneg.mpr ha), sub_sub_sub_cancel_right]
  · rw [max_eq_right (sub_nonpos.mpr ha), max_eq_right (by linarith : 0 - (b - a) ≤ 0),
      max_eq_right (sub_nonpos.mpr (ha.trans h))]

private theorem cost_deficit (p : Pair) :
    max (δ - p.1) 0 ^ 2 + max (δ - p.2) 0 ^ 2 =
      deficit δ p ^ 2 + max (deficit δ p - |p.1 - p.2|) 0 ^ 2 := by
  unfold deficit
  rcases le_total p.1 p.2 with h | h
  · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), second_deficit h]
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h), second_deficit h, add_comm]

private theorem cost_strict (d : ℝ) :
    StrictMonoOn (fun s : ℝ => s ^ 2 + max (s - d) 0 ^ 2) (Ici 0) := by
  intro a ha b hb hab
  exact add_lt_add_of_lt_of_le (pow_lt_pow_left₀ hab ha (by decide : 2 ≠ 0))
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right hab.le d) le_rfl) 2)

private theorem scale_cost (hδ : 0 < δ) (p : Pair) :
    let f := fun d => reach δ d / δ
    let y := scaleDeficit δ f p
    let g := max (δ - y.1) 0 ^ 2 + max (δ - y.2) 0 ^ 2
    (g ≤ δ ^ 2 ↔ 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
    (g = δ ^ 2 ↔ min p.1 p.2 = 0) := by
  intro f y g
  let d := |p.1 - p.2|
  obtain ⟨hpos, _, he⟩ := reach_spec hδ (abs_nonneg (p.1 - p.2))
  have hf : 0 < f d := div_pos hpos hδ
  have ha : deficit δ y = f d * deficit δ p := deficit_scale hf
  have hb : f d * δ = reach δ d := div_mul_cancel₀ _ hδ.ne'
  have hg : g = deficit δ y ^ 2 + max (deficit δ y - d) 0 ^ 2 := by
    unfold g
    rw [cost_deficit, show y.1 - y.2 = p.1 - p.2 from difference_scale δ f p]
  have hy : deficit δ y ∈ Ici (0 : ℝ) := le_max_right _ _
  have hr : reach δ d ∈ Ici (0 : ℝ) := hpos.le
  have hd : deficit δ p = δ ↔ min p.1 p.2 = 0 := by
    unfold deficit
    rcases le_total (min p.1 p.2) δ with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      exact sub_eq_self
    · rw [max_eq_right (sub_nonpos.mpr h)]
      exact iff_of_false hδ.ne (hδ.trans_le h).ne'
  constructor
  · rw [hg, ← he, (cost_strict d).le_iff_le hy hr, ha, ← hb,
      mul_le_mul_iff_right₀ hf, deficit, max_le_iff, and_iff_left hδ.le,
      sub_le_self_iff, le_min_iff]
  · rw [hg, ← he, (cost_strict d).injOn.eq_iff hy hr, ha, ← hb,
      mul_right_inj' hf.ne', hd]

/-- A diagonal deformation of the quadrant. The two directions of the
equivalence are needed for surjectivity on a rounded surface piece.
Both ends of every nonconstant displacement stay within the 2δ box. -/
theorem exists_rounding_plane (hδ : 0 < δ) :
    ∃ H : Pair ≃ₜ Pair, ∀ p : Pair,
      (H p).1 - (H p).2 = p.1 - p.2 ∧
      (max (δ - (H p).1) 0 ^ 2 + max (δ - (H p).2) 0 ^ 2 ≤ δ ^ 2 ↔
        0 ≤ p.1 ∧ 0 ≤ p.2) ∧
      (max (δ - (H p).1) 0 ^ 2 + max (δ - (H p).2) 0 ^ 2 = δ ^ 2 ↔
        min p.1 p.2 = 0) ∧
      ((0 ≤ p.1 ∧ 0 ≤ p.2) → H p ≠ p → ‖p‖ < 2 * δ ∧ ‖H p‖ < 2 * δ) := by
  let f := fun d => reach δ d / δ
  let g := fun d => (f d)⁻¹
  have hf (d) (hd : 0 ≤ d) : 0 < f d := div_pos (reach_spec hδ hd).1 hδ
  have hg (d) (hd : 0 ≤ d) : 0 < g d := inv_pos.mpr (hf d hd)
  have he (d) (hd : δ ≤ d) : f d = 1 := by unfold f; rw [reach_far hδ hd, div_self hδ.ne']
  have he' (d) (hd : δ ≤ d) : g d = 1 := by unfold g; rw [he d hd, inv_one]
  have hc : Continuous f := by unfold f reach; fun_prop
  have hcg : Continuous (scaleDeficit δ g) := by
    have hc' : Continuous (fun p : Pair => g |p.1 - p.2|) :=
      (hc.comp (continuous_fst.sub continuous_snd).abs).inv₀ (fun p => (hf _ (abs_nonneg _)).ne')
    have hdf : Continuous (deficit δ) := by unfold deficit; fun_prop
    have hr := ((continuous_const (y := (1 : ℝ))).sub hc').mul hdf
    exact (continuous_fst.add hr).prodMk (continuous_snd.add hr)
  let H : Pair ≃ₜ Pair := {
    toFun := scaleDeficit δ f
    invFun := scaleDeficit δ g
    left_inv := scale_inverse hf (fun d hd => inv_mul_cancel₀ (hf d hd).ne')
    right_inv := scale_inverse hg (fun d hd => mul_inv_cancel₀ (hf d hd).ne')
    continuous_toFun := continuous_scale hc
    continuous_invFun := hcg }
  refine ⟨H, fun p => ⟨difference_scale _ _ _, (scale_cost hδ p).1,
    (scale_cost hδ p).2, ?_⟩⟩
  intro hp hne
  have h₁ : f |p.1 - p.2| ≤ 1 := (div_le_one hδ).mpr (reach_spec hδ (abs_nonneg _)).2.1
  have hs : 0 ≤ (1 - f |p.1 - p.2|) * deficit δ p :=
    mul_nonneg (sub_nonneg.mpr h₁) (le_max_right _ _)
  have hp' : 0 ≤ (H p).1 ∧ 0 ≤ (H p).2 := ⟨add_nonneg hp.1 hs, add_nonneg hp.2 hs⟩
  refine ⟨scale_small hδ he hp hne, scale_small hδ he' hp' ?_⟩
  change H.symm (H p) ≠ H p
  rw [H.symm_apply_apply]
  exact Ne.symm hne

end RemovableSingularityLean.FiniteGenus
