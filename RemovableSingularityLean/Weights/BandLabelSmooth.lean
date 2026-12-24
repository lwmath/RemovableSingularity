/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCumulativeSmooth
public import RemovableSingularityLean.Weights.BandSideSmooth
public import RemovableSingularityLean.Weights.BandSidePositive
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Joint regularity on the full bias interval for each piece of a label
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {x : E3} {s : Finset ℝ} {a w : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ T y b : ℝ}

theorem band_label_smooth (h0 : (0 : ℝ) ∈ s) (hy : y ∈ s) (hne : y ≠ 0)
    (ha : ContDiffAt ℝ 1 (a y) x) (hay : a y x ≠ 0)
    (hw : ∀ c ∈ s, ContDiffAt ℝ 1 (w c) x) (hp : ∀ c ∈ s, 0 < w c x)
    (hk : Continuous k) (hi : Integrable k) (θ : ℝ) :
    let r := fun z b => a b z
    let m := fun z b => w b z
    let f := fun z => bandSideJump (r z) (m z) k θ y (bandSideBase s (m z) y)
    let g := fun b z => bandSideChange s (r z) (m z) k θ y b
    (∃ U ∈ 𝓝 x, IsOpen U ∧ ContDiffOn ℝ 1 f.uncurry (U ×ˢ I₀)) ∧
    ∀ b ∈ bandOpposite s y, ∃ U ∈ 𝓝 x, IsOpen U ∧ ContDiffOn ℝ 1 (g b).uncurry (U ×ˢ I₀) := by
  intro r m f g
  have hc := band_cumulative_smooth hk hi
  have hs : bandNearSide s y ⊆ s := by
    unfold bandNearSide
    split <;> exact Finset.filter_subset _ _
  have hbase : ContDiffAt ℝ 1 (fun z => bandSideBase s (m z) y) x :=
    ContDiffAt.sum fun c h => hw c (hs h)
  refine ⟨band_side_smooth hc ha (hw y hy) hbase hay (hp y hy)
    (band_side_base_pos hp h0 hne) θ,?_⟩
  intro b hb
  have hb' := band_opposite_subset s y hb
  have hprior : ContDiffAt ℝ 1 (fun z => bandSidePrior s (m z) y b) x :=
    hbase.add (ContDiffAt.sum fun c h => hw c (band_opposite_subset s y (Finset.mem_filter.mp h).1))
  have hpr : 0 < bandSidePrior s (m x) y b := band_side_prior_pos hp h0 hne b
  obtain ⟨U,hU,ho,hu⟩ := band_side_smooth hc ha (hw y hy) hprior hay (hp y hy) hpr θ
  obtain ⟨V,hV,ho',hv⟩ := band_side_smooth hc ha (hw y hy) (hprior.add (hw b hb')) hay
    (hp y hy) (add_pos hpr (hp b hb')) θ
  refine ⟨U ∩ V,inter_mem hU hV,ho.inter ho',?_⟩
  exact (hv.mono (prod_mono_left inter_subset_right)).sub (hu.mono (prod_mono_left inter_subset_left))

end RemovableSingularityLean.Weights
