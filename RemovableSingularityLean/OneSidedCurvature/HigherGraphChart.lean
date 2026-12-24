/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentHeight
public import RemovableSingularityLean.FiniteGenus.NormalCharts
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unscaled tangent charts for the weak curvature identities

§4. Choose genuine orthogonal projection coordinates.
The chart radius and the preliminary Hessian bound can depend on the
given point. No properness or global choice of normal is necessary.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria FiniteGenus
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "B" => ball (0 : Plane)

variable {S : Set E3} {x n : E3} {I : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ}

/-- The tangent graph with the prescribed horizontal derivative is a
normal chart. In particular its second derivative is normal at zero. -/
theorem higher_graph_normal_chart (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, I w⟫ = 0)
    (hu : ContDiffAt ℝ 2 u 0) (hu₀ : u 0 = 0) (hd₀ : D u 0 = 0)
    (hm : ∀ᶠ y in 𝓝 0, tangentGraph x I n u y ∈ S)
    (hinv : ∀ᶠ z in 𝓝 x, z ∈ S →
      tangentGraph x I n u (I.toContinuousLinearMap.adjoint (z - x)) = z) :
    normal_chart S x n (tangentGraph x I n u) := by
  let X := tangentGraph x I n u
  have hc : ContDiffAt ℝ 2 X 0 :=
    contDiffAt_const.add (I.toContinuousLinearMap.contDiff.contDiffAt.add
      (hu.smul contDiffAt_const))
  have hj (w) : ⟪n, w⟫ = 0 ↔ ∃ z, I z = w := by
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_right, ← gap_frame_range hn hi]
    rfl
  refine ⟨hn, by simp [tangentGraph, hu₀], hc, hm, ⟨I.toContinuousLinearMap.adjoint,
    ?_, hinv⟩, ⟨I, ?_, hj⟩, ?_⟩
  · filter_upwards with a
    apply I.injective
    rw [white_projection_split hn hj]
    simp [tangentGraph, inner_add_right, hi, real_inner_smul_right, hn]
  · intro a
    rw [fderiv_tangentGraph_apply x I n (hu.differentiableAt (by decide)), hd₀]
    simp
  intro v w
  refine ⟨D (D u) 0 v w, ?_⟩
  have he : (fun y => D X y w) =ᶠ[𝓝 0] fun y => I w + D u y w • n :=
    (hu.eventually (by simp)).mono fun _ hy =>
      fderiv_tangentGraph_apply x I n (hy.differentiableAt (by decide)) _
  have hx := (hc.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd := (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hX := hx.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w 0)
  have hV := ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w 0)).smul_const n).const_add
    (I w)
  simpa [X] using DFunLike.congr_fun (hX.unique (hV.congr_of_eventuallyEq he)) v

private theorem higher_graph_center (hs : embedded_surface S) (hx : x ∈ S) :
    ∃ (n : E3) (I : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      let X := tangentGraph x I n u
      let Q := I.toContinuousLinearMap.adjoint
      ‖n‖ = 1 ∧ (∀ w, ⟪n, I w⟫ = 0) ∧ u 0 = 0 ∧ D u 0 = 0 ∧ ContDiffAt ℝ 2 u 0 ∧
      (∀ᶠ y in 𝓝 0, X y ∈ S ∧ Q (X y - x) = y) ∧ (∀ᶠ z in 𝓝 x, z ∈ S → X (Q (z - x)) = z) := by
  let n := gapBaseNormal S x x
  have hn : ‖n‖ = 1 := norm_gapBaseNormal hs hx
  obtain ⟨I, _, hi, _, _⟩ := exists_tangent_frame hn
  let Q := I.toContinuousLinearMap.adjoint
  have hj (w) : ⟪n, w⟫ = 0 ↔ ∃ z, I z = w := by
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_right, ← gap_frame_range hn hi]
    rfl
  have hp (v) : I (Q v) + ⟪n, v⟫ • n = v := eq_sub_iff_add_eq.mp (white_projection_split hn hj v)
  have ht : 31 / 32 ≤ tangentCosine S n x := by
    change 31 / 32 ≤ |⟪n, n⟫|
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  obtain ⟨g, r, hr, hc, _, hg, hQ, hinv⟩ := exists_tangent_inverse hs hx hn hp ht x
  rw [sub_self] at hc hg hQ
  have hg₀ : g 0 = x := by simpa only [sub_self] using hinv.self_of_nhdsWithin hx
  let u := fun y => ⟪n, g y - x⟫
  have hu₀ : u 0 = 0 := by simp [u, hg₀]
  have hu : ContDiffAt ℝ 2 u 0 := contDiffAt_const.inner ℝ (hc.sub contDiffAt_const)
  let X := tangentGraph x I n u
  have he : X =ᶠ[𝓝 0] g := by
    filter_upwards [ball_mem_nhds (0 : Plane) hr] with y hy
    have hv := hp (g y - x)
    rw [map_sub, hQ y hy] at hv
    exact (congrArg (x + ·) hv).trans (add_sub_cancel _ _)
  have hm : ∀ᶠ y in 𝓝 0, X y ∈ S ∧ Q (X y - x) = y := by
    filter_upwards [ball_mem_nhds (0 : Plane) hr, he] with y hy he'
    rw [he', map_sub, hQ y hy]
    exact ⟨hg hy, rfl⟩
  have hd := tangentGraph_slope_zero hs hx (n := n) rfl hi (hu.differentiableAt (by decide))
    hu₀ (hm.mono fun _ hy => hy.1)
  refine ⟨n, I, u, hn, hi, hu₀, hd, hu, hm, ?_⟩
  have hlim : Tendsto (fun z => Q (z - x)) (𝓝 x) (𝓝 0) := by
    have hQ' : Continuous (fun z => Q (z - x)) := Q.continuous.comp (continuous_id.sub continuous_const)
    simpa only [sub_self, map_zero] using hQ'.tendsto x
  filter_upwards [hlim.eventually he, eventually_nhdsWithin_iff.mp hinv] with z he' hz hzS
  change X (Q (z - x)) = z
  rw [he', map_sub]
  exact hz hzS

/-- Shrink to a disk where the height has bounded derivatives and every
point has a relative neighborhood in the image. -/
theorem higher_graph_disk (hs : embedded_surface S) (hx : x ∈ S)
    (hx' : x ∈ ball (0 : E3) (1 / 2)) :
    ∃ (n : E3) (I : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ) (R H : ℝ),
      let X := tangentGraph x I n u
      let Q := I.toContinuousLinearMap.adjoint
      0 < R ∧ 0 ≤ H ∧ ‖n‖ = 1 ∧ (∀ w, ⟪n, I w⟫ = 0) ∧ u 0 = 0 ∧ D u 0 = 0 ∧
      X 0 = x ∧ normal_chart S x n X ∧
      (∀ y ∈ B R, ContDiffAt ℝ 2 u y) ∧ (∀ y ∈ B R, ContDiffAt ℝ 2 X y) ∧
      (∀ y ∈ B R, ‖D u y‖ ≤ 4 / 3) ∧ (∀ y ∈ B R, ‖D (D u) y‖ ≤ H) ∧
      ∀ y ∈ B R, X y ∈ S ∩ ball 0 (1 / 2) ∧ Q (X y - x) = y ∧
        ∀ V ∈ 𝓝 y, X '' V ∈ 𝓝[S] (X y) := by
  obtain ⟨n, I, u, hn, hi, hu₀, hd₀, hu, hm, hinv⟩ := higher_graph_center hs hx
  let X := tangentGraph x I n u
  let Q := I.toContinuousLinearMap.adjoint
  have hc : normal_chart S x n X :=
    higher_graph_normal_chart hn hi hu hu₀ hd₀ (hm.mono fun _ hy => hy.1) hinv
  have hX : ContDiffAt ℝ 2 X 0 := hc.2.2.1
  have hlim : Tendsto X (𝓝 0) (𝓝 x) := hc.2.1 ▸ hX.continuousAt.tendsto
  let H := ‖D (D u) 0‖ + 1
  have hd : ∀ᶠ y in 𝓝 0, ‖D u y‖ < 4 / 3 :=
    (hu.continuousAt_fderiv (by decide)).norm.eventually_lt_const
      (show ‖D u 0‖ < 4 / 3 by rw [hd₀, norm_zero]; norm_num)
  have hH : ∀ᶠ y in 𝓝 0, ‖D (D u) y‖ < H :=
    ((hu.fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero).norm.eventually_lt_const
      (lt_add_one _)
  have hnear : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ 2 u y ∧ ContDiffAt ℝ 2 X y ∧
      ‖D u y‖ ≤ 4 / 3 ∧ ‖D (D u) y‖ ≤ H ∧ X y ∈ S ∩ ball 0 (1 / 2) ∧
      Q (X y - x) = y ∧ ∀ V ∈ 𝓝 y, X '' V ∈ 𝓝[S] (X y) := by
    filter_upwards [hu.eventually (by simp), hX.eventually (by simp), hd, hH, hm,
      hlim.eventually (isOpen_ball.eventually_mem hx'), hlim.eventually hinv.eventually_nhds]
      with y hy hy' hslope hhess hm' hball he
    refine ⟨hy, hy', hslope.le, hhess.le, ⟨hm'.1, hball⟩, hm'.2, ?_⟩
    intro V hV
    have hQ : Continuous (fun z => Q (z - x)) := Q.continuous.comp (continuous_id.sub continuous_const)
    have ht : Tendsto (fun z => Q (z - x)) (𝓝 (X y)) (𝓝 y) := by
      have hxy : Q (X y - x) = y := hm'.2
      have h := hQ.tendsto (X y)
      rwa [hxy] at h
    apply mem_nhdsWithin_iff_eventually.mpr
    filter_upwards [ht hV, he] with z hz hz' hzS
    exact ⟨Q (z - x), hz, hz' hzS⟩
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  exact ⟨n, I, u, R, H, hR, by unfold H; positivity, hn, hi, hu₀, hd₀, hc.2.1, hc,
    fun _ hy => (hsub hy).1, fun _ hy => (hsub hy).2.1, fun _ hy => (hsub hy).2.2.1,
    fun _ hy => (hsub hy).2.2.2.1, fun _ hy => (hsub hy).2.2.2.2⟩

end RemovableSingularityLean.OneSidedCurvature
