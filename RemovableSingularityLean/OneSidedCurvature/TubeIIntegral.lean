/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeISplit
import RemovableSingularityLean.OneSidedCurvature.TubeWeightIntegral
import RemovableSingularityLean.OneSidedCurvature.MassCutGradient
import RemovableSingularityLean.OneSidedCurvature.TubeMarginCutoff
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Positivity

/-!
# The inner cutoff and signed energy comparison

§4. Restrict the cutoff to the oriented window
and transfer the energy bound to the inner region.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}
open scoped ENNReal
local notation "E" => ENNReal.ofReal


theorem tube_i_cutoff {V : Set E3} {χ : E3 → ℝ} {L : ℝ} (hs : embedded_surface S)
    (hp : proper_in S U) (hv : V ⊆ U)
    (hc : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ) (ht : tsupport χ ⊆ V)
    (hl : ∀ x, ‖D χ x‖ ≤ L) :
    HasCompactSupport ((S ∩ V).domRestrict χ) ∧ (∃ K, LipschitzOnWith K χ (S ∩ V)) ∧
    ∀ x ∈ S, ‖gapBaseGradient S χ x‖ ≤ L := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hc one_ne_zero
  refine ⟨?_,⟨K,hK.lipschitzOnWith⟩,fun x hx =>
    (mass_cut_gradient hs hx (hc.differentiable one_ne_zero x)).trans (hl x)⟩
  have hk' : IsCompact ((Subtype.val : ↥(S ∩ V) → E3) ⁻¹' tsupport χ) := by
    rw [Subtype.isCompact_iff,image_preimage_eq_inter_range,Subtype.range_coe,inter_comm,
      inter_assoc,inter_eq_self_of_subset_right ht]
    exact hp.isCompact_inter hk (ht.trans hv)
  exact HasCompactSupport.of_support_subset_isCompact hk' fun x hx =>
    subset_tsupport χ (show x.val ∈ Function.support χ from hx)

theorem tube_i_integral {V : Set E3} {I Q T P J χ : E3 → ℝ} {a b c k : ℝ}
    (hm : MeasurableSet M) (hv : MeasurableSet V) (hs : V ⊆ M) (hχ : ∀ x ∈ V, χ x = 1)
    (ht : ContinuousOn T M) (hi : ContinuousOn I M) (hp : ContinuousOn P M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hn : ∀ x ∈ M, 0 ≤ I x)
    (hJ : IntegrableOn J M μ) (hz : (∫ x in M, J x ∂μ) = 0)
    (h : ∀ᵐ x ∂(μ).restrict M, χ x ^ 2 * I x -
      (a * (Q x + T x) + b * I x + c * P x) ≤ k * J x) :
    (∫⁻ y in V, E (I y) ∂μ) ≤
      E a * ((∫⁻ y in M, E (Q y) ∂μ) + (∫⁻ y in M, E (T y) ∂μ)) +
      E b * (∫⁻ y in M, E (I y) ∂μ) + E c * (∫⁻ y in M, E (P y) ∂μ) := by
  have hz' : (∫ x in M, k * J x ∂μ) = 0 := by rw [integral_const_mul,hz,mul_zero]
  have hn' : ∀ᵐ x ∂(μ).restrict M, 0 ≤ χ x ^ 2 * I x :=
    (ae_restrict_mem hm).mono fun x hx => mul_nonneg (sq_nonneg _) (hn x hx)
  refine le_trans ?_ ((tube_weight_integral (hJ.const_mul k) hz' hn' h).trans
    (tube_i_split hm ht hi hp ha hb hc))
  refine le_trans ?_ (lintegral_mono_set hs)
  refine setLIntegral_mono' hv fun y hy => ?_
  simp only [hχ y hy,one_pow,one_mul,le_refl]


end RemovableSingularityLean.OneSidedCurvature
