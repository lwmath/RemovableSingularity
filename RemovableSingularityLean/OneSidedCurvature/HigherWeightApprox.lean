/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
import RemovableSingularityLean.OneSidedCurvature.HigherChartApprox
import RemovableSingularityLean.OneSidedCurvature.HigherCutoffApprox
import RemovableSingularityLean.OneSidedCurvature.HigherApproxSum
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Admissible approximation of the weighted stability test

§4. Keep the original support of the ambient cutoff. Each
partition term uses its own chart approximation at the same sequence index.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter LocalGeometry
open scoped ENNReal ContDiff Topology Manifold

local notation "μ" => surfaceMeasure E3

theorem higher_weight_approx {F : E3 → E3 → ℝ} {S K : Set E3} {ζ : E3 → ℝ}
    {L : E3 → E3} {α : ℝ} (hα : 0 ≤ α) (hs : embedded_surface S)
    (hk : IsCompact K) (hks : K ⊆ S) (hm : μ K < ⊤)
    (hζ : ContDiff ℝ 1 ζ) (hv : ContinuousOn (higherSurfaceV F S) K)
    (hcov : ∀ x ∈ K, ∃ A : HigherFluxChart F S, x ∈ A.O)
    (hL : ∀ A : HigherFluxChart F S, ∀ᵐ z ∂(μ).restrict (S ∩ A.O), L z = A.L z) :
    let w := fun z => higherSurfaceV F S z ^ α
    let T := fun z => (α * w z) • L z
    ∃ u : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (u n)) ∧ (∀ n, tsupport (u n) ⊆ tsupport ζ) ∧
      Tendsto (fun n => eLpNorm (u n - w * ζ) 2 ((μ).restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (gapBaseGradient S (u n) -
        (w • gapBaseGradient S ζ + ζ • T)) 2 ((μ).restrict K)) atTop (𝓝 0) := by
  classical
  intro w T
  have hw : ContinuousOn w K := hv.rpow_const (fun _ _ => Or.inr hα)
  let O := fun A : HigherFluxChart F S => A.O
  obtain ⟨s,hsub⟩ := hk.elim_finite_subcover O (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr (hcov x hx))
  have hku : K ⊆ ⋃ j : s, O j.val := by
    intro x h
    obtain ⟨j,hj,hjx⟩ := mem_iUnion₂.mp (hsub h)
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hjx⟩
  obtain ⟨W,hW,hkw,hsub',hc⟩ := exists_open_between_and_isCompact_closure hk
    (isOpen_iUnion (fun _ : s => isOpen_interior)) hku
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E3)
    hc.isClosed (fun j : s => O j.val) (fun _ => isOpen_interior) hsub'
  let f : s → E3 → ℝ := fun j => (ρ j : E3 → ℝ) * ζ
  have hf (j) : ContDiff ℝ 1 (f j) :=
    ((contMDiff_iff_contDiff.mp (ρ j).contMDiff).of_le (by simp)).mul hζ
  have he (x) (hx : x ∈ K) : ζ =ᶠ[𝓝 x] fun z => ∑ j, f j z := by
    filter_upwards [hW.mem_nhds (hkw hx)] with z hz
    simp only [f, Pi.mul_apply, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
      ρ.sum_eq_one (subset_closure hz), one_mul]
  choose ψ hψ ht _ hd using fun j : s => j.val.chart_approx hs (hL j.val) α
  let φ := fun j n => ψ j n * f j
  have hψ' (j n) : ContDiff ℝ 1 (ψ j n) := (hψ j n).of_le (by simp)
  have hc' (j n) : ContDiff ℝ 1 (φ j n) := (hψ' j n).mul (hf j)
  have ha (j : s) : Tendsto (fun n => eLpNorm (gapBaseGradient S (ψ j n) - T) 2
      ((μ).restrict (K ∩ O j.val))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hd j)
      (fun _ => zero_le) fun n => ?_
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _
      (inter_subset_inter hks (Subset.refl _)))
  obtain ⟨hu,huv,hug⟩ := higher_approx_sum hs hk.measurableSet hks hζ hf he hc'
    (fun j => higher_cutoff_approx hs hk hks hm (show IsOpen (O j.val) from isOpen_interior)
      (hf j) (tsupport_mul_subset_left.trans (hρ j)) hw (hψ' j)
      ((ht j).mono (inter_subset_inter hks (Subset.refl _))) (ha j))
  refine ⟨_,hu,?_,huv,hug⟩
  intro n
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (by simp [φ, f, image_eq_zero_of_notMem_tsupport hn])

end RemovableSingularityLean.OneSidedCurvature
