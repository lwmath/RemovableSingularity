/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleDisk
public import RemovableSingularityLean.Weights.BandHeightSurface
import RemovableSingularityLean.Weights.BandCubeFrameGerm
import RemovableSingularityLean.OneSidedCurvature.NHSheetEquations
import RemovableSingularityLean.OneSidedCurvature.NHSheetOrientation
import RemovableSingularityLean.OneSidedCurvature.NHTraceGraphGeometry
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum

/-!
# The physical logarithmic field in a moving graph chart

§7. For a single hit the chart supplied by the normal
lift also gives weak derivatives of each physical field component.
Only the values of the original weight enter on the graph. The
differentiation uses its pullback by the retraction.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry OneSidedCurvature InnerProductSpace MeasureTheory Topology
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

variable {r : ℝ} {q : ℝ≥0∞}
local notation "U" => ball (0:Plane) r
local notation "K" => closedBall (0:Plane) r
local notation "μ" => volume.restrict U

variable {S : Set E3} {c n : E3} {i : Plane →ₗᵢ[ℝ] E3}
  {s : ℝ} {u H : Plane → ℝ} {h w : E3 → ℝ}
  {p m : E3 → E3} {M : ℝ} {δ : ℕ → ℝ} {l : ℕ}
  {A : Finset ℝ} {a : ℝ → E3 → ℝ}

theorem band_curl_scale_chart (hS : embedded_surface S) (hs : 0 < s) (hn : ‖n‖ = 1)
    (hi : ∀ v, ⟪n,v⟫ = 0 ↔ ∃ z, i z = v) (hu : tubeWallUnit S c n s i u) (h0 : u 0 = 0)
    (hf : bandFrame S M δ l c p m A a)
    (hl : ∃ C V, V ∈ 𝓝 c ∧ LipschitzOnWith C w V) (hd : ContDiffAt ℝ 1 h c)
    {B : Fin 2 → Fin 2 → Plane → ℝ} (hp : 1 ≤ q)
    (hH : ∀ x ∈ ball (0:Plane) (1/2), 0 < H x ∧ ContDiffAt ℝ 1 H x)
    (hw : ∀ k j,
      let D₀ := ball (0:Plane) (1/2)
      MemLp (B k j) q (volume.restrict D₀) ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D₀ →
        (∫ x in D₀, ψ x * B k j x) = -(∫ x in D₀, D ψ x (b j) * D H x (b k))) :
    let Y := fun z => c + s • (i z + u z • n)
    (∀ᶠ z in 𝓝 (0:Plane), h (Y z) = s * H z) →
    ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1/2 ∧
      ∀ L : Plane → Cov, (∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 L x) →
      ∀ j : Fin 2, ∃ g : Plane → ℝ, nhWeakDisk r q (b j)
        (fun x => L x (bandHeightField S h w (Y x))) g := by
  intro Y he
  let E := nhGraphFrame i n u
  let Q := i.toContinuousLinearMap.adjoint
  let N := nhGraphNormal i n u
  let F := (w ∘ p) ∘ Y
  let G := fun x => (s * H x)⁻¹
  have hperp (v) : ⟪n,i v⟫ = 0 := (hi _).mpr ⟨v,rfl⟩
  have hx (x) (hx : x ∈ ball (0:Plane) 1) := nh_graph_diff hn hperp (hu.1 x hx)
  have hc (x) (h : x ∈ ball (0:Plane) 1) : ContDiffAt ℝ 2 Y x :=
    contDiffAt_const.add ((contDiffAt_const (c := s)).smul (hx x h).1)
  have ht : Tendsto Y (𝓝 0) (𝓝 c) := by
    have hy : Y 0 = c := by simp [Y,h0]
    simpa only [hy] using (hc 0 (mem_ball_self zero_lt_one)).continuousAt.tendsto
  have hsmall : ∀ᶠ x in 𝓝 (0:Plane), ContDiffAt ℝ 1 h (Y x) ∧
      (∀ᶠ z in 𝓝 x, h (Y z) = s * H z) :=
    (ht.eventually (hd.eventually (by simp))).and (eventually_eventually_nhds.mpr he)
  obtain ⟨d,hd',hsub⟩ := Metric.mem_nhds_iff.mp hsmall
  filter_upwards [band_height_lip_retraction hs hi hu h0 hf hl,
    (eventually_lt_nhds hd').filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with r hr hrd hr'
  refine ⟨hr',?_⟩
  intro L hL j
  have h₀ : closedBall (0:Plane) r ⊆ ball 0 (1/2) := closedBall_subset_ball hr'
  have h₁ : closedBall (0:Plane) r ⊆ ball 0 1 := h₀.trans (ball_subset_ball (by norm_num))
  have hE (k) (x) (h : x ∈ closedBall (0:Plane) r) : ContDiffAt ℝ 1 (E k) x :=
    nh_graph_frame_smooth hn hperp (hx x (h₁ h)).2.1 _
  have hG (x) (h : x ∈ closedBall (0:Plane) r) : ContDiffAt ℝ 1 G x :=
    (contDiffAt_const.mul (hH x (h₀ h)).2).inv (mul_pos hs (hH x (h₀ h)).1).ne'
  have hF : ∀ᵐ x ∂volume.restrict (ball (0:Plane) r), DifferentiableAt ℝ F x := by
    filter_upwards [hr.2.2,ae_restrict_mem measurableSet_ball] with x hx' h
    exact hx'.comp x ((hc x (h₁ (ball_subset_closedBall h))).differentiableAt (by decide))
  obtain ⟨g,hg⟩ := band_curl_scale_disk (Q := Q) hp
    (band_height_subdisk hr' (fun x hx' => (hH x hx').2) hw) hE hr.2.1 hF hG hL j
  refine ⟨g,band_curl_scale_disk_congr hg ?_⟩
  intro x hxr
  obtain ⟨hh,hgerm⟩ := hsub (closedBall_subset_ball hrd hxr)
  have hsign : gapBaseNormal S (Y x) (Y x) = N x ∨ gapBaseNormal S (Y x) (Y x) = -N x :=
    (nh_sheet_shape hS hs hn hi hu (h₁ hxr)).imp And.left And.left
  have heq : bandTangent (gapBaseNormal S (Y x) (Y x)) h (Y x) = nhChartGradient Q E H x := by
    rw [bandTangent,band_cube_proj_sign hsign]
    exact nh_sheet_tangent hs hn hperp (hu.1 x (h₁ hxr)) (hH x (h₀ hxr)).2
      (hh.differentiableAt one_ne_zero) hgerm
  rw [bandHeightField,heq,hgerm.self_of_nhds,div_eq_mul_inv]
  simp only [G,Function.comp_apply,hr.1 x hxr,Y]

end RemovableSingularityLean.Weights
