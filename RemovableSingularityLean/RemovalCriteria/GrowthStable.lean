/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthStableTest
public import RemovableSingularityLean.RemovalCriteria.GrowthIntegrable
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Ring

/-!
# Weighted curvature from the stability inequality

§3. The radial part of the cutoff derivative costs
s²/2 times the weighted area.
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

theorem growth_stable {C : ℝ} (hC : 0 < C) {S W : Set E3} {ζ : E3 → ℝ}
    (hS : embedded_surface S) (hp : proper_in S P₀)
    (ho : IsOpen W) (hw : W ⊆ P₀) (hμ : μ (S ∩ W) < ⊤)
    (hζ : ContDiff ℝ 1 ζ) (hk : HasCompactSupport ζ) (ht : tsupport ζ ⊆ W)
    (hstab : ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      (∫ x in S ∩ W, gapBaseCurvature S x ^ 2 * φ x ^ 2 ∂μ) ≤
        C * (∫ x in S ∩ W, ‖gapBaseGradient S φ x‖ ^ 2 + φ x ^ 2 ∂μ)) (s : ℝ) :
    let M := S ∩ W
    (∫ x in M, ‖x‖ ^ s * gapBaseCurvature S x ^ 2 * ζ x ^ 2 ∂μ) ≤
      C * (s ^ 2 / 2 * (∫ x in M, ‖x‖ ^ (s - 2) * ζ x ^ 2 ∂μ) +
        2 * (∫ x in M, ‖x‖ ^ s * ‖gapBaseGradient S ζ x‖ ^ 2 ∂μ) +
        (∫ x in M, ‖x‖ ^ s * ζ x ^ 2 ∂μ)) := by
  intro M
  let v := fun x => ‖x‖ ^ (s / 2) * ζ x
  have hm : MeasurableSet M := (measurableSet_gap_surface hS).inter ho.measurableSet
  have h₀ : (0:E3) ∉ tsupport ζ := fun h => (hw (ht h)).2 rfl
  obtain ⟨hv,hv',h⟩ := growth_stable_test hS hζ h₀ s
  have hvc : HasCompactSupport v := hk.of_isClosed_subset (isClosed_tsupport _) hv'
  have hvw : tsupport v ⊆ W := hv'.trans ht
  have hsq (x) (hx : x ∈ M) := h x hx.1 (hp.1 hx.1).2
  have hid : (∫ x in M, ‖x‖ ^ s * gapBaseCurvature S x ^ 2 * ζ x ^ 2 ∂μ) =
      (∫ x in M, gapBaseCurvature S x ^ 2 * v x ^ 2 ∂μ) := by
    refine setIntegral_congr_fun hm fun x hx => ?_
    unfold v
    rw [(hsq x hx).1]
    ring
  refine hid.trans_le ((hstab v hv hvc hvw).trans (mul_le_mul_of_nonneg_left ?_ hC.le))
  have hi := growth_integrable hS hp ho hw hμ hζ hk ht
  have hd := (hi (s - 2)).1.const_mul (s ^ 2 / 2)
  have hg := (hi s).2.2.1.const_mul 2
  have hz := (hi s).1
  have hi' := growth_integrable hS hp ho hw hμ hv hvc hvw 0
  have hv₁ : IntegrableOn (fun x => ‖gapBaseGradient S v x‖ ^ 2) M μ := by
    simpa only [Real.rpow_zero,one_mul] using hi'.2.2.1
  have hv₂ : IntegrableOn (fun x => v x ^ 2) M μ := by
    simpa only [Real.rpow_zero,one_mul] using hi'.1
  rw [← integral_const_mul,← integral_const_mul,← integral_add' hd hg,
    ← integral_add (hd.add hg) hz]
  refine integral_mono_ae (hv₁.add hv₂) ((hd.add hg).add hz) ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  exact add_le_add (hsq x hx).2 (hsq x hx).1.le

end RemovableSingularityLean.RemovalCriteria
