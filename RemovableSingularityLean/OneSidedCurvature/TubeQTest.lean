/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightTest
import RemovableSingularityLean.OneSidedCurvature.WeightJet
import RemovableSingularityLean.OneSidedCurvature.WeightPower
import RemovableSingularityLean.OneSidedCurvature.WeightCutoff
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Positivity

/-!
# Height test for the weighted curvature integral

§4. Use a compactly supported C¹ representative of the
weighted cutoff on the surface. Its tangential first jet agrees there.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_q_test {K V : Set E3} {χ H f : E3 → ℝ} {β L : ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (hv : V ⊆ U)
    (hc : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ) (ht : tsupport χ ⊆ V)
    (hn : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (h₁ : ∀ x ∈ K, χ x = 1)
    (hl : ∀ x, ‖D χ x‖ ≤ L)
    (hH : ∀ x ∈ S, 0 < H x) (hh : ∀ x ∈ S, ContDiffAt ℝ 1 H x)
    (hg : ∀ x ∈ S, ‖gapBaseGradient S H x‖ ≤ 2 * f x) (hβ : 0 < β) :
    ∃ u : E3 → ℝ, HasCompactSupport (S.domRestrict u) ∧
      (∃ C, LipschitzOnWith C u S) ∧ (∀ x ∈ S ∩ K, u x ^ 2 = H x ^ (-β)) ∧
      (∀ x ∈ S, x ∉ V → u x = 0 ∧ gapBaseGradient S u x = 0) ∧
      ∀ x ∈ S, 0 ≤ u x ∧ u x ≤ H x ^ (-β / 2) ∧
        ‖gapBaseGradient S u x‖ ≤ H x ^ (-β / 2) * (L + 2 * (β / 2) * (f x / H x)) := by
  obtain ⟨u,hu,hku,htu,hnu,he⟩ := weight_cutoff hp hc hk (ht.trans hv)
    (fun x => (hn x).1) hH hh (-β / 2)
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hku hu one_ne_zero
  refine ⟨u,?_,⟨C,hC.lipschitzOnWith⟩,?_,?_,?_⟩
  · have hk' : IsCompact ((Subtype.val : S → E3) ⁻¹' tsupport u) := by
      rw [Subtype.isCompact_iff,image_preimage_eq_inter_range,Subtype.range_coe,inter_comm]
      exact hp.isCompact_inter hku (htu.trans (ht.trans hv))
    exact HasCompactSupport.of_support_subset_isCompact hk' fun x hx =>
      subset_tsupport u (show x.val ∈ Function.support u from hx)
  · intro x hx
    simp only [he hx.1,h₁ x hx.2,one_mul]
    simpa using weight_power_eq (hH x hx.1) (by norm_num : (0 : ℝ) < 2) β
  · intro x hx hx'
    have hz := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport u from
      fun h => hx' (ht (htu h)))
    refine ⟨hz.self_of_nhds,?_⟩
    simp [gapBaseGradient,gapTangentialGradient,gradientWithin,
      (hz.filter_mono nhdsWithin_le_nhds).fderivWithin_eq_of_mem hx]
  intro x hx
  refine ⟨hnu x,?_,?_⟩
  · rw [he hx]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hH x hx).le _) (hn x).2
  have hjet := weight_jet hs hx (hc.differentiable one_ne_zero x)
    ((hh x hx).differentiableAt one_ne_zero) (hH x hx) (hn x) (hl x) (hg x hx) hβ zero_lt_two
  have heq : u =ᶠ[𝓝[S] x] fun y => χ y * H y ^ (-β / 2) :=
    by filter_upwards [self_mem_nhdsWithin] with y hy using he hy
  simpa only [gapBaseGradient,gapTangentialGradient,gradientWithin,
    heq.fderivWithin_eq_of_mem hx] using hjet

end RemovableSingularityLean.OneSidedCurvature
