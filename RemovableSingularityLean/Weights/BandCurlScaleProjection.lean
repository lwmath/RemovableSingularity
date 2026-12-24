/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleSum
public import RemovableSingularityLean.Weights.BandCurlScaleSobolev
import RemovableSingularityLean.OneSidedCurvature.NHTraceGraphEquation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Scaling each actual graph before approximation

§7. Use the original lift on its planar disk.
For a dilation of the ambient surface the height graph and its
affine projection acquire reciprocal factors.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry OneSidedCurvature InnerProductSpace MeasureTheory Topology
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "Cov" => E3 →L[ℝ] ℝ


local notation "μ" => surfaceMeasure E3

theorem band_curl_scale_projection_limit {S V : Set E3} {c n : E3} {R s : ℝ}
    (hR : 0 < R) (hV : ∀ z ∈ V, R • z ∈ S) {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} (hs : 0 < s) (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n,v⟫ = 0 ↔ ∃ z, i z = v)
    (hu : tubeWallUnit S (R • c) n s i u) (h0 : u 0 = 0) {F : E3 → E3}
    {A : E3 → Cov} (ha : ContDiffAt ℝ 1 A (R • c)) :
    let Y := fun z => R • c + s • (i z + u z • n)
    (∀ᶠ r in 𝓝[>] (0:ℝ), r < 1/2 ∧
      ∀ L : Plane → Cov, (∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 L x) →
      ∀ j : Fin 2, ∃ g : Plane → ℝ, nhWeakDisk r 4 (b j) (fun x => L x (F (Y x))) g) →
    ∃ U ∈ 𝓝[V] c, ∃ (ψ : ℕ → E3 → ℝ) (L : E3 → E3),
      (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      TendstoUniformlyOn ψ (fun z => A (R • z) (F (R • z))) atTop U ∧
      MemLp L 2 ((μ).restrict U) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - L) 2 ((μ).restrict U)) atTop (𝓝 0) := by
  intro Y hw
  let X := fun y => R⁻¹ • Y y
  let Q := s⁻¹ • i.toContinuousLinearMap.adjoint
  have hperp (v) : ⟪n,i v⟫ = 0 := (hi _).mpr ⟨v,rfl⟩
  have hq (y) : Q (Y y - R • c) = y := by
    obtain ⟨_,h₀,h₁⟩ := nh_graph_projection hperp
    simp only [Q,Y,add_sub_cancel_left,smul_apply,map_smul,map_add,h₀,h₁,
      smul_zero,add_zero,smul_inv_smul₀ hs.ne']
  have hc (y) (hy : y ∈ ball (0:Plane) 1) : ContDiffAt ℝ 2 Y y :=
    contDiffAt_const.add ((contDiffAt_const (c := s)).smul
      (nh_graph_diff hn hperp (hu.1 y hy)).1)
  have hy : Y 0 = R • c := by simp [Y,h0]
  have ht : Tendsto Y (𝓝 0) (𝓝 (R • c)) := by
    simpa only [hy] using (hc 0 (mem_ball_self zero_lt_one)).continuousAt.tendsto
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp
    (ht.eventually (ha.eventually (by simp)))
  obtain ⟨r,⟨hr,hrd⟩,hr',hh⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo (0:ℝ) d
    from Ioo_mem_nhdsGT hd).and hw).exists
  have h₁ : closedBall (0:Plane) r ⊆ ball 0 1 :=
    (closedBall_subset_ball hr').trans (ball_subset_ball (by norm_num))
  have he (y) : R • X y = Y y := smul_inv_smul₀ hR.ne' _
  have hx (y) (h : y ∈ ball (0:Plane) r) : ContDiffAt ℝ 2 X y :=
    (contDiffAt_const (c := R⁻¹)).smul (hc y (h₁ (ball_subset_closedBall h)))
  have hp (y) (_ : y ∈ ball (0:Plane) r) : (R • Q) (X y - c) = y := by
    rw [smul_apply,← map_smul,smul_sub,he,hq]
  have hmem : X '' ball 0 (r/2) ∈ 𝓝[V] c := by
    have hm : Y '' ball 0 1 ∈ 𝓝[S] (R • c) := by
      rw [← hy]
      exact (hu.2.2 0 (mem_ball_self zero_lt_one)).2
    have ht' : Tendsto (fun z : E3 => R • z) (𝓝[V] c) (𝓝[S] (R • c)) :=
      ((continuous_id.const_smul R).continuousWithinAt).tendsto_nhdsWithin hV
    have hz : Tendsto (fun z : E3 => Q (R • z - R • c)) (𝓝 c) (𝓝 0) := by
      have h : Continuous (fun z : E3 => Q (R • z - R • c)) :=
        Q.continuous.comp ((continuous_id.const_smul R).sub continuous_const)
      simpa only [sub_self,map_zero] using h.tendsto c
    filter_upwards [ht' hm,nhdsWithin_le_nhds (hz (ball_mem_nhds _ (half_pos hr)))]
      with z hz' h
    obtain ⟨y,_,hy'⟩ := hz'
    change Q (R • z - R • c) ∈ ball 0 (r/2) at h
    change Y y = R • z at hy'
    rw [← hy',hq] at h
    exact ⟨y,h,by rw [show X y = R⁻¹ • Y y from rfl,hy',inv_smul_smul₀ hR.ne']⟩
  refine ⟨_,hmem,band_curl_scale_smooth (half_pos hr) (half_lt_self hr) hx hp ?_⟩
  have ha' (x) (h : x ∈ closedBall (0:Plane) r) : ContDiffAt ℝ 1 (A ∘ Y) x :=
    (show ContDiffAt ℝ 1 A (Y x) from hsub (closedBall_subset_ball hrd h)).comp x
      ((hc x (h₁ h)).of_le (by decide))
  simpa only [he,Function.comp_apply] using hh (A ∘ Y) ha'

end RemovableSingularityLean.Weights
