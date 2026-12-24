/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSideTerminal
public import RemovableSingularityLean.Weights.BandStopVelocity

/-!
# Identifying the summed upper trace of one label

Only meetings strictly before the stop are included. A meeting
at the stop contributes through the two terminal values.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {x : E3} {s : Finset ℝ} {a w : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ T y b : ℝ}

@[expose] noncomputable def bandStopTrace (s : Finset ℝ) (a : ℝ → E3 → ℝ)
    (m k : ℝ → ℝ) (θ T y : ℝ) (x : E3) : Form :=
  if y ∈ terminalAtoms s 0 T then
    (2:ℝ) • (terminalDrop s m k θ T 0 y •
      ((if 0 < y then 1 else -1 : ℝ) • fderiv ℝ (bandClipBias (bandTerminalBias a T y)) x))
  else 0

theorem band_stop_trace (ha : ∀ c ∈ s, a c x = c) (h0 : (0 : ℝ) ∈ s)
    (hy : y ∈ s) (hne : y ≠ 0) (hc : ∀ c ∈ s, ContinuousAt (a c) x)
    (ht : 0 < T) (m k : ℝ → ℝ) (θ : ℝ) :
    let r := fun c => a c x
    let h := bandLabelStop a T y
    let f := bandSideJump r m k θ y (bandSideBase s m y)
    let g := bandSideChange s r m k θ y
    (2:ℝ) • ((f (h x) + ∑ b ∈ bandOpposite s y with bandLabelMeet a y b x < h x,
      g b (h x)) • fderiv ℝ (bandClipBias h) x) = bandStopTrace s a m k θ T y x := by
  intro r h f g
  have hc' : ContinuousAt h x :=
    (band_label_endpoints hy ((ha y hy).trans_ne hne) hc T).1
  have hv := band_stop_velocity (hc y hy) (ha y hy) hne T
  unfold bandStopTrace
  rw [← hv]
  by_cases hu : h x ∈ Ioo (1/4:ℝ) (3/4)
  · obtain ⟨hb,he⟩ := band_side_terminal_value (a := r) (m := m) ha h0 hy hne ht hu k θ
    rw [ite_eq_left hb]
    exact congrArg (fun c : ℝ => (2:ℝ) • (c • fderiv ℝ (bandClipBias h) x)) he
  · have he : fderiv ℝ (bandClipBias h) x = 0 := by
      rw [band_clip_bias hc',ite_eq_right hu]
    change _ = if y ∈ terminalAtoms s 0 T then
      (2:ℝ) • (terminalDrop s m k θ T 0 y • fderiv ℝ (bandClipBias h) x) else 0
    simp [he]

end RemovableSingularityLean.Weights
