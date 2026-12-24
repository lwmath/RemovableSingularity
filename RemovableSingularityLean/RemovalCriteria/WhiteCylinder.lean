/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteBand
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crossing the cylinder on each radial trajectory

§3. Small tilt at the inner endpoint propagates along the
whole band. Height is then Lipschitz with constant less than one
as a function of radius. The squared planar radius increases
strictly, without a lower bound for the projected radius at entry.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

local notation "q" => (fun y : E3 => ‖y‖ ^ 2 / 2)
variable {S : Set E3} {hs : embedded_surface S} {x y n : E3} {R r : ℝ}

private theorem cylinder_velocity (hx : x ∈ S)
    (ht : ‖surfaceProjection hs x n‖ ≤ 1 / 8) {t : ℝ}
    (hv : ‖t • whiteVelocity hs x‖ ≤ 2) : |⟪t • whiteVelocity hs x, n⟫| ≤ 1 / 4 := by
  obtain ⟨f, hf⟩ := hs _ hx
  let v := t • whiteVelocity hs x
  have hm : v ∈ (fderiv ℝ f x).ker := by
    unfold v whiteVelocity
    rw [surfaceProjection_of_equation hs hx hf]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      ((fderiv ℝ f x).ker.starProjection_apply_mem _))
  have he : ⟪v, n⟫ = ⟪v, surfaceProjection hs x n⟫ := by
    rw [surfaceProjection_of_equation hs hx hf]
    exact sub_eq_zero.mp (by
      rw [← inner_sub_right, real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero n v hm)
  rw [show t • whiteVelocity hs x = v from rfl, he]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hv ht (norm_nonneg _) (by norm_num)).trans (by norm_num))

private theorem cylinder_sq (hn : ‖n‖ = 1) (x : E3) :
    ‖x - ⟪x, n⟫ • n‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, n⟫ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right]
  ring

private theorem cylinder_increase (hn : ‖n‖ = 1) (h : ‖x‖ < ‖y‖)
    (hh : |⟪y, n⟫ - ⟪x, n⟫| ≤ 1 / 4 * (‖y‖ - ‖x‖)) :
    ‖x - ⟪x, n⟫ • n‖ ^ 2 < ‖y - ⟪y, n⟫ • n‖ ^ 2 := by
  have hs : |⟪y, n⟫ + ⟪x, n⟫| ≤ ‖y‖ + ‖x‖ := by
    simpa only [hn, mul_one] using (abs_add_le _ _).trans
      (add_le_add (abs_real_inner_le_norm y n) (abs_real_inner_le_norm x n))
  have hd : ⟪y, n⟫ ^ 2 - ⟪x, n⟫ ^ 2 < ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
    rw [sq_sub_sq, sq_sub_sq]
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul hs hh (abs_nonneg _) (add_nonneg (norm_nonneg _)
      (norm_nonneg _))) (mul_lt_mul_of_pos_left (by linarith)
        (add_pos_of_pos_of_nonneg ((norm_nonneg _).trans_lt h) (norm_nonneg _)))
  rw [cylinder_sq hn, cylinder_sq hn]
  linarith

private theorem cylinder_interval (hn : ‖n‖ = 1) (hr : 0 < r)
    {γ : ℝ → E3} (hc : ContinuousOn γ (Icc (r / 2) (2 * r)))
    (hg : ∀ t ∈ Icc (r / 2) (2 * r), ‖γ t‖ = t ∧
      HasDerivAt γ (t • whiteVelocity hs (γ t)) t ∧
      |⟪t • whiteVelocity hs (γ t), n⟫| ≤ 1 / 4) :
    ∃ t ∈ Ioo (r / 2) (2 * r), ‖γ t - ⟪γ t, n⟫ • n‖ = r ∧
      ∀ s ∈ Icc (r / 2) (2 * r), ‖γ s - ⟪γ s, n⟫ • n‖ = r → s = t := by
  let I := Icc (r / 2) (2 * r)
  let F := fun t => ‖γ t - ⟪γ t, n⟫ • n‖ ^ 2
  have hd (t) (ht : t ∈ I) :
      HasDerivWithinAt (fun s => ⟪γ s, n⟫) ⟪t • whiteVelocity hs (γ t), n⟫ I t := by
    simpa only [inner_zero_right, zero_add] using
      ((hg t ht).2.1.inner ℝ (hasDerivAt_const t n)).hasDerivWithinAt (s := I)
  have he {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
      |⟪γ b, n⟫ - ⟪γ a, n⟫| ≤ 1 / 4 * (b - a) := by
    have hu := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => ⟪t • whiteVelocity hs (γ t), n⟫) hd
      (fun t ht => by rw [Real.norm_eq_abs]; exact (hg t ht).2.2) ha hb
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hu
  have hmono : StrictMonoOn F I := by
    intro a ha b hb hab
    apply cylinder_increase hn
    · rwa [(hg a ha).1, (hg b hb).1]
    · rw [(hg a ha).1, (hg b hb).1]
      exact he ha hb hab.le
  have hle : r / 2 ≤ 2 * r := by linarith
  have ha := left_mem_Icc.mpr hle
  have hb := right_mem_Icc.mpr hle
  have hh : |⟪γ (2 * r), n⟫| ≤ r := by
    have h₁ := abs_real_inner_le_norm (γ (r / 2)) n
    rw [hn, mul_one, (hg _ ha).1] at h₁
    linarith [abs_sub_abs_le_abs_sub ⟪γ (2 * r), n⟫ ⟪γ (r / 2), n⟫, he ha hb hle]
  have hi : r ^ 2 ∈ Ioo (F (r / 2)) (F (2 * r)) := by
    unfold F
    rw [cylinder_sq hn, cylinder_sq hn, (hg _ ha).1, (hg _ hb).1]
    exact ⟨by nlinarith [sq_nonneg ⟪γ (r / 2), n⟫],
      by nlinarith [sq_le_sq.mpr (hh.trans (le_abs_self r))]⟩
  have hf : ContinuousOn F I :=
    (hc.sub ((hc.inner (𝕜 := ℝ) (continuousOn_const (c := n))).smul continuousOn_const)).norm.pow 2
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hle hf (Ioo_subset_Icc_self hi)
  have ho : t ∈ Ioo (r / 2) (2 * r) := by
    refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
    · exact fun h => hi.1.ne ((congrArg F h).trans ht')
    · exact fun h => hi.2.ne (ht'.symm.trans (congrArg F h))
  refine ⟨t, ho, (sq_eq_sq₀ (norm_nonneg _) hr.le).mp ht', ?_⟩
  intro s hs' hs''
  exact hmono.injOn hs' ht ((congrArg (· ^ 2) hs'').trans ht'.symm)

/-- For every sufficiently small band, the cylinder of middle radius
cuts each radial flow segment with small initial tilt exactly once.
The threshold precedes the choice of direction, level and trajectory. -/
theorem white_cylinder_crossing (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R r : ℝ} {x y n : E3}, 0 < r → 2 * r < δ →
      surface_critical S 0 R q = ∅ → whiteTravel hs R x y →
      ‖x‖ = r / 2 → ‖y‖ = 2 * r → ‖n‖ = 1 → ‖surfaceProjection hs x n‖ ≤ 1 / 16 →
      ∃ z, whiteTravel hs R x z ∧ ‖z‖ ∈ Ioo (r / 2) (2 * r) ∧
        ‖z - ⟪z, n⟫ • n‖ = r ∧ ‖surfaceProjection hs z n‖ ≤ 1 / 8 ∧
        ∀ w, whiteTravel hs R x w → ‖w‖ ∈ Icc (r / 2) (2 * r) →
          ‖w - ⟪w, n⟫ • n‖ = r → w = z := by
  obtain ⟨δ, hδ, hband⟩ := white_radial_band hs hp hdec (show (0 : ℝ) < 1 / 16 by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro R r x y n hr hrδ hz h hx hy hn htilt
  obtain ⟨⟨γ, _, _, hg, hl, _⟩, _⟩ := hband h (by linarith) (by linarith) (by linarith)
  rw [hx, hy] at hg hl
  have hv (t) (ht : t ∈ Icc (r / 2) (2 * r)) :
      ‖surfaceProjection hs (γ t) n‖ ≤ 1 / 8 := by
    obtain ⟨htr, hm, ht', _, hd⟩ := hg t ht
    have hu := (hband htr (by linarith [ht.1]) (by linarith [ht.2])
      (by linarith [ht.2])).2
    have hh := (surfaceProjection hs (γ t) - surfaceProjection hs x).le_opNorm n
    rw [sub_apply, hn, mul_one] at hh
    linarith [norm_le_norm_sub_add (surfaceProjection hs (γ t) n) (surfaceProjection hs x n)]
  obtain ⟨t, ho, ht', hu⟩ := cylinder_interval (hs := hs) hn hr hl.continuousOn
    (fun s h' => ⟨(hg _ h').2.2.1, (hg _ h').2.2.2.1,
      cylinder_velocity (hg _ h').2.1 (hv s h') (hg _ h').2.2.2.2⟩)
  have ht := Ioo_subset_Icc_self ho
  refine ⟨γ t, (hg t ht).1, (hg t ht).2.2.1.symm ▸ ho, ht', hv t ht, ?_⟩
  intro z htr hm he
  have hsame : z = γ ‖z‖ := htr.unique (hg _ hm).1 hz (by simp only [(hg _ hm).2.2.1])
  have ht'' : ‖z‖ = t := hu _ hm (by rwa [← hsame])
  exact hsame.trans (congrArg γ ht'')

end RemovableSingularityLean.RemovalCriteria
