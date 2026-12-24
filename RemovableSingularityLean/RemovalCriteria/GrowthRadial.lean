/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthRadialWindow
import RemovableSingularityLean.LocalGeometry.SVLimit
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The radial energy inequality

§3. A compactly supported ambient C¹ cutoff suffices
for the dyadic annuli. Keep the two integrals on the right separate,
including the exact factor two on the mixed term.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

local notation "B" => ball (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)} : Set E3)

theorem growth_radial {F : E3 → E3 → ℝ} {S W : Set E3} {l s : ℝ} {ζ : E3 → ℝ}
    (hl : 0 < l) (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hS : embedded_surface S) (hp : proper_in S P₀) (hstat : stationary F S P₀)
    (ho : IsOpen W) (hw : W ⊆ P₀) (hμ : μ (S ∩ W) < ⊤)
    (hs : s ≤ 1) (hζ : ContDiff ℝ 1 ζ)
    (hk : HasCompactSupport ζ) (ht : tsupport ζ ⊆ W) :
    let M := S ∩ W
    s * (∫ x in M, ‖x‖ ^ (s - 2) * ζ x ^ 2 ∂μ) ≤
      (∫ x in M, ‖x‖ ^ s * gapBaseCurvature S x ^ 2 * ζ x ^ 2 ∂μ) +
      2 * (∫ x in M, ‖x‖ ^ (s - 1) * |ζ x| * ‖gapBaseGradient S ζ x‖ ∂μ) := by
  intro M
  obtain ⟨hg,D,hD,hzero,h⟩ :=
    growth_radial_window hl hb hh hf hS hp hstat ho hw hs hζ hk ht
  have hm : MeasurableSet M := (measurableSet_gap_surface hS).inter ho.measurableSet
  have hpow (t : ℝ) : ContinuousOn (fun x : E3 => ‖x‖ ^ t) M :=
    continuous_norm.continuousOn.rpow_const
      (fun _ hx => Or.inl (norm_ne_zero_iff.mpr (hp.1 hx.1).2))
  have hi {v : E3 → ℝ} (hc : ContinuousOn v M) (hv : ∀ x, ζ x = 0 → v x = 0) :
      IntegrableOn v M μ :=
    sv_integrable hm hμ hc (hp.isCompact_inter hk (ht.trans hw)) (inter_subset_inter_right S ht)
      (fun x hx hne => ⟨hx.1,subset_tsupport ζ (mt (hv x) hne)⟩)
  have hc : ContinuousOn ζ M := hζ.continuous.continuousOn
  have hκ : ContinuousOn (gapBaseCurvature S) M :=
    (continuousOn_gapBaseCurvature hS).mono inter_subset_left
  have h₁ := hi ((hpow (s - 2)).mul (hc.pow 2)) (fun x hx => by simp [hx])
  have h₂ := hi (((hpow s).mul (hκ.pow 2)).mul (hc.pow 2)) (fun x hx => by simp [hx])
  have h₃ := hi (((hpow (s - 1)).mul hc.abs).mul hg.norm) (fun x hx => by simp [hx])
  have H := integral_mono_ae (h₁.const_mul s) ((hD.add h₂).add (h₃.const_mul 2))
    ((ae_restrict_mem hm).mono fun x hx => by
      simpa only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,← mul_assoc] using h x hx)
  rw [integral_const_mul,integral_add' (hD.add h₂) (h₃.const_mul 2),integral_add' hD h₂,
    hzero,zero_add,integral_const_mul] at H
  exact H

end RemovableSingularityLean.RemovalCriteria
