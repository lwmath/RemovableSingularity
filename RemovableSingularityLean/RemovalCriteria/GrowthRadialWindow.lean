/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthRadialIBP
public import RemovableSingularityLean.RemovalCriteria.GrowthRadialPoint
public import RemovableSingularityLean.OneSidedCurvature.HigherWindowShape
public import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import RemovableSingularityLean.LocalGeometry.SVCover
import RemovableSingularityLean.LocalGeometry.SVSmooth
import RemovableSingularityLean.LocalGeometry.TSNormal
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Curvature and radial divergence on a punctured surface

§3. The normal on the punctured ball is obtained from
proper embeddedness. The moving frame computes the original curvature
and the projected gradient agrees with the surface gradient.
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

open OneSidedCurvature

theorem growth_radial_window {F : E3 → E3 → ℝ} {S W : Set E3} {l s : ℝ} {ζ : E3 → ℝ}
    (hl : 0 < l) (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hS : embedded_surface S) (hp : proper_in S P₀) (hstat : stationary F S P₀)
    (ho : IsOpen W) (hw : W ⊆ P₀) (hs : s ≤ 1) (hζ : ContDiff ℝ 1 ζ)
    (hk : HasCompactSupport ζ) (ht : tsupport ζ ⊆ W) :
    let M := S ∩ W
    let u := fun y => ‖y‖ ^ (s - 2) * ζ y ^ 2
    ContinuousOn (gapBaseGradient S ζ) M ∧
    ∃ D : E3 → ℝ, IntegrableOn D M μ ∧ (∫ x in M, D x ∂μ) = 0 ∧
      ∀ x ∈ M, s * u x ≤ D x + ‖x‖ ^ s * gapBaseCurvature S x ^ 2 * ζ x ^ 2 +
        2 * ‖x‖ ^ (s - 1) * |ζ x| * ‖gapBaseGradient S ζ x‖ := by
  intro M u
  obtain ⟨N,_,hN,hn⟩ := ts_normal hS hp
  have hc : ContinuousOn N M := hN.mono inter_subset_left
  have hu : ContDiff ℝ 1 u := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport ζ
    · have h₀ : x ≠ 0 := (hw (ht hx)).2
      exact ((contDiffAt_norm ℝ h₀).rpow_const_of_ne (norm_ne_zero_iff.mpr h₀)).mul
        (hζ.contDiffAt.pow 2)
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hx] with y hy
    simp [u,image_eq_zero_of_notMem_tsupport hy]
  have hcov := sv_cover hS ho hc (fun y hy => hn y hy.1)
  have hg (x) (hx : x ∈ M) : gapBaseGradient S ζ x = (svJet M N ζ x).2 :=
    higher_window_gradient hS ho hx (hn x hx.1) ζ
  refine ⟨(sv_smooth_continuous hcov hc hζ).snd.congr (fun x hx => hg x hx),?_⟩
  obtain ⟨f,htan,hκ⟩ := higher_window_fields hl hb hh hf hS
    (massStationary.of_punctured hstat) ho (hw.trans sdiff_subset) hc (fun y hy => hn y hy.1)
  have hframe (y) (hy : y ∈ M) := (htan y hy).2.2.2
  have hku : M ∩ tsupport u ⊆ S ∩ tsupport ζ := by
    have hsub : tsupport u ⊆ tsupport ζ := by
      refine closure_mono fun x hx h => hx ?_
      simp [u,h]
    exact fun _ hx => ⟨hx.1.1,hsub hx.2⟩
  obtain ⟨hi,hz⟩ := growth_radial_ibp ((measurableSet_gap_surface hS).inter ho.measurableSet)
    hcov (f := f) (fun y hy => ⟨(hframe y hy).1,(hframe y hy).2.1⟩)
    (hp.isCompact_inter hk (ht.trans hw)) (inter_subset_inter_right S ht) hu hku
  refine ⟨_,hi,hz,?_⟩
  intro x hx
  rw [hg x hx,sv_smooth_jet hcov hζ hx]
  exact growth_radial_point (n := N x) (show x ≠ 0 from (hp.1 hx.1).2) hs
    (hframe x hx).1 (hκ x hx) hζ

end RemovableSingularityLean.RemovalCriteria
