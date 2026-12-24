/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapMixed
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Ordered partial derivatives suffice for joint bounds

§2. The nine terms of H2 place all position
slots before all normal slots. Commuting adjacent directions converts
every choice of axes to one of these orders.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem gap_third_apply {f : W → ℝ} {x : W} (a b c : W) :
    iteratedFDeriv ℝ 3 f x ![a, b, c] = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

private theorem gap_third_swap_left {f : W → ℝ} {x : W}
    (hf : ContDiffAt ℝ 3 f x) (a b c : W) :
    iteratedFDeriv ℝ 3 f x ![a, b, c] = iteratedFDeriv ℝ 3 f x ![b, a, c] := by
  have hd : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by decide)
  rw [gap_third_apply, gap_third_apply, hd.isSymmSndFDerivAt (by simp) a b]

private theorem gap_third_swap_right {f : W → ℝ} {x : W}
    (hf : ContDiffAt ℝ 3 f x) (a b c : W) :
    iteratedFDeriv ℝ 3 f x ![a, b, c] = iteratedFDeriv ℝ 3 f x ![a, c, b] := by
  let H := fderiv ℝ (fderiv ℝ f)
  have hc : ContDiffAt ℝ 1 H x :=
    (hf.fderiv_right (m := 2) (by decide)).fderiv_right (by decide)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt
  have he (v w : W) : fderiv ℝ (fun y => H y v w) x a = fderiv ℝ H x a v w := by
    have h := (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) w x)
    rw [h.fderiv]
    simp
  have hs : (fun y => H y b c) =ᶠ[𝓝 x] fun y => H y c b := by
    filter_upwards [hf.eventually (by decide)] with y hy
    exact hy.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num) b c
  rw [gap_third_apply, gap_third_apply, ← he b c, ← he c b, hs.fderiv_eq]

omit [NormedSpace ℝ W] in
private theorem gap_unit_slot {v : W × W} (hv : ‖v‖ = 1) (ho : v.1 = 0 ∨ v.2 = 0) :
    ∃ a : W, ‖a‖ = 1 ∧ (v = (a, 0) ∨ v = (0, a)) := by
  rcases v with ⟨a, b⟩
  rcases ho with h | h
  · change a = 0 at h
    subst a
    exact ⟨b, by simpa [Prod.norm_def, norm_nonneg] using hv, Or.inr rfl⟩
  · change b = 0 at h
    subst b
    exact ⟨a, by simpa [Prod.norm_def, norm_nonneg] using hv, Or.inl rfl⟩

/-- The nine ordered mixed derivatives give joint bounds through order
three, with factor eight in the product norm. -/
theorem gap_joint_bounds_of_ordered_mixed {F : W × W → ℝ} {p : W × W} {M : ℝ}
    (hF : ContDiffAt ℝ 3 F p) (hM : 0 ≤ M)
    (h : ∀ w : Fin 3 → W, (∀ j, ‖w j‖ = 1) →
      ‖iteratedFDeriv ℝ 1 F p ![(w 0, 0)]‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 1 F p ![(0, w 0)]‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 2 F p ![(w 0, 0), (w 1, 0)]‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 2 F p ![(w 0, 0), (0, w 1)]‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 2 F p ![(0, w 0), (0, w 1)]‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 3 F p ![(w 0, 0), (w 1, 0), (w 2, 0)]‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 3 F p ![(w 0, 0), (w 1, 0), (0, w 2)]‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 3 F p ![(w 0, 0), (0, w 1), (0, w 2)]‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 3 F p ![(0, w 0), (0, w 1), (0, w 2)]‖ ≤ M) :
    ‖fderiv ℝ F p‖ ≤ 8 * M ∧ ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ 8 * M ∧
    ‖iteratedFDeriv ℝ 3 F p‖ ≤ 8 * M := by
  have H {a b c : W} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :=
    h ![a, b, c] (by intro j; fin_cases j <;> simp [ha, hb, hc])
  apply gap_joint_bounds_of_mixed hM
  intro j hj hj' v hv ho
  have hj'' : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj'' with rfl | rfl | rfl
  · obtain ⟨a, ha, ea⟩ := gap_unit_slot (hv 0) (ho 0)
    rw [show v = ![v 0] by funext i; fin_cases i; rfl]
    rcases ea with e | e <;> rw [e]
    · exact (H ha ha ha).1
    · exact (H ha ha ha).2.1
  · obtain ⟨a, ha, ea⟩ := gap_unit_slot (hv 0) (ho 0)
    obtain ⟨b, hb, eb⟩ := gap_unit_slot (hv 1) (ho 1)
    rw [show v = ![v 0, v 1] by funext i; fin_cases i <;> rfl]
    rcases ea with e | e <;> rcases eb with f | f <;> rw [e, f]
    · exact (H ha hb hb).2.2.1
    · exact (H ha hb hb).2.2.2.1
    · have hsym := hF.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
      rw [IsSymmSndFDerivAt.iteratedFDeriv_cons (hf := hsym)]
      exact (H hb ha ha).2.2.2.1
    · exact (H ha hb hb).2.2.2.2.1
  · obtain ⟨a, ha, ea⟩ := gap_unit_slot (hv 0) (ho 0)
    obtain ⟨b, hb, eb⟩ := gap_unit_slot (hv 1) (ho 1)
    obtain ⟨c, hc, ec⟩ := gap_unit_slot (hv 2) (ho 2)
    rw [show v = ![v 0, v 1, v 2] by funext i; fin_cases i <;> rfl]
    rcases ea with e | e <;> rcases eb with f | f <;> rcases ec with g | g <;> rw [e, f, g]
    · exact (H ha hb hc).2.2.2.2.2.1
    · exact (H ha hb hc).2.2.2.2.2.2.1
    · rw [gap_third_swap_right hF]
      exact (H ha hc hb).2.2.2.2.2.2.1
    · exact (H ha hb hc).2.2.2.2.2.2.2.1
    · rw [gap_third_swap_left hF, gap_third_swap_right hF]
      exact (H hb hc ha).2.2.2.2.2.2.1
    · rw [gap_third_swap_left hF]
      exact (H hb ha hc).2.2.2.2.2.2.2.1
    · rw [gap_third_swap_right hF, gap_third_swap_left hF]
      exact (H hc ha hb).2.2.2.2.2.2.2.1
    · exact (H ha hb hc).2.2.2.2.2.2.2.2

end RemovableSingularityLean.LocalGeometry
