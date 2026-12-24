/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelEndpoints
public import RemovableSingularityLean.Weights.BandLabelSmooth
public import RemovableSingularityLean.Weights.BandTracedGate

/-!
# Assembling the traces of all the moving intervals for one label
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {x : E3} {s : Finset ℝ} {a w : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ T y b : ℝ}

@[expose] noncomputable def bandLabelTrace (s : Finset ℝ) (a w : ℝ → E3 → ℝ)
    (k : ℝ → ℝ) (θ T y : ℝ) (x : E3) : Form :=
  let r := fun z b => a b z
  let m := fun z b => w b z
  let f := fun z => bandSideJump (r z) (m z) k θ y (bandSideBase s (m z) y)
  let g := fun b z => bandSideChange s (r z) (m z) k θ y b
  let h := bandLabelStop a T y
  bandSliceTrace (fun _ => 0) h f x +
    ∑ b ∈ bandOpposite s y, bandSliceTrace (bandLabelMeet a y b) h (g b) x

theorem band_label_traces (h0 : (0 : ℝ) ∈ s) (hy : y ∈ s) (hne : y ≠ 0)
    (ha : ∀ c ∈ s, ContDiffAt ℝ 1 (a c) x) (hay : a y x ≠ 0)
    (hw : ∀ c ∈ s, ContDiffAt ℝ 1 (w c) x) (hp : ∀ c ∈ s, 0 < w c x)
    (hk : Continuous k) (hi : Integrable k) (θ : ℝ)
    (hr : bandLabelRegular s a T y x) :
    let r := fun z b => a b z
    let m := fun z b => w b z
    let f := fun z => bandSideJump (r z) (m z) k θ y (bandSideBase s (m z) y)
    let g := fun b z => bandSideChange s (r z) (m z) k θ y b
    let h := bandLabelStop a T y
    let l := bandLabelMeet a y
    bandTraced x
      (fun z u => bandGate y 0 (h z) (f z) u +
        ∑ b ∈ bandOpposite s y, bandGate y (l b z) (h z) (g b z) u)
      (fun z => bandSlice 0 (h z) (f z) +
        ∑ b ∈ bandOpposite s y, bandSlice (l b z) (h z) (g b z))
      (bandLabelTrace s a w k θ T y x) := by
  intro r m f g h l
  obtain ⟨hf,hg⟩ := band_label_smooth h0 hy hne (ha y hy) hay hw hp hk hi θ
  obtain ⟨hh,hl⟩ := band_label_endpoints hy hay (fun c hc => (ha c hc).continuousAt) T
  have hd : DifferentiableAt ℝ (bandClipBias (fun z => min 0 (h z))) x := by
    rw [band_initial_lower]
    exact differentiableAt_const _
  have ht := band_traced_gate (l := fun _ => 0) hf continuousAt_const hh hd hr.1 y
  exact band_traced_sum (s := bandOpposite s y)
    (g := fun b z => bandGate y (l b z) (h z) (g b z))
    (h := fun b z => bandSlice (l b z) (h z) (g b z))
    (l := fun b => bandSliceTrace (l b) h (g b) x) ht
    (fun b hb => band_traced_gate (hg b hb) (hl b hb) hh (hr.2 b hb) hr.1 y)

end RemovableSingularityLean.Weights
