/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPrimitiveBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Interpolation between the two powers of the inverse radius

§6. Integrate in log radius with the prescribed
initial value. The coefficient 16 yields the required slope
at transition width 32/η.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory
open scoped Topology ContDiff Interval

@[expose] noncomputable def bandPsi (φ : ℝ → ℝ) (η t s : ℝ) : ℝ :=
  exp (-η * log t - η/2 * (log s - log t) -
    16 * ∫ v in (0:ℝ)..η/32 * (log s - log t), φ v)

theorem band_psi_smooth {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (η t : ℝ) :
    ContDiffOn ℝ ∞ (bandPsi φ η t) (Ioi 0) := by
  obtain ⟨hf,_⟩ := band_primitive hc
  intro s hs
  have hl : ContDiffAt ℝ ∞ log s := Real.contDiffAt_log.mpr (ne_of_gt hs)
  exact ((contDiffAt_const.sub (contDiffAt_const.mul (hl.sub contDiffAt_const))).sub
    (contDiffAt_const.mul (hf.contDiffAt.comp s
      (contDiffAt_const.mul (hl.sub contDiffAt_const))))).exp.contDiffWithinAt

theorem band_psi_deriv {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (η t u : ℝ) :
    HasDerivAt (fun v => log (bandPsi φ η t (exp v)))
      (-(η/2) * (1 + φ (η/32 * (u - log t)))) u := by
  simp only [bandPsi,log_exp]
  obtain ⟨_,hd⟩ := band_primitive hc
  have h := (hasDerivAt_id' u).sub_const (log t)
  have h₁ := (h.const_mul (η/2)).const_sub (-η * log t)
  have h₂ := ((hd (η/32 * (u-log t))).comp u (h.const_mul (η/32))).const_mul 16
  convert h₁.sub h₂ using 1
  · rfl
  ring

theorem band_psi_full {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hm : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    {η t s : ℝ} (hη : 0 < η) (ht : 0 < t) (hs : t ≤ s) :
    bandPsi φ η t s = s ^ (-η) := by
  have he := (band_primitive_bounds hc hm hl hr).2.1 _
    (mul_nonneg (div_nonneg hη.le (by norm_num : (0:ℝ) ≤ 32)) (sub_nonneg.mpr (log_le_log ht hs)))
  dsimp only at he
  rw [bandPsi,he,rpow_def_of_pos (ht.trans_le hs)]
  congr 1
  ring

end RemovableSingularityLean.Weights
