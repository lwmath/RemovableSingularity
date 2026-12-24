/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteEndGraph
public import RemovableSingularityLean.RemovalCriteria.WhiteTraceEstimate
import RemovableSingularityLean.RemovalCriteria.WhiteTraceInterpolation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small angular Hölder seminorm on the actual cylindrical cuts

§3. Use the fixed exponent one quarter for the comparison disk.
The angular trace is divided by the radius before interpolation.
All constants are common to every component and every small radius.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

variable {S : Set E3} {C : ℝ}

theorem white_end_graph_holder (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0))
    (hC : 0 ≤ C) (htrace :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : E3, ‖n‖ = 1 →
      ∀ j : ℂ →ₗᵢ[ℝ] E3, (∀ w : E3, ⟪w,n⟫ = 0 ↔ ∃ z, j z = w) →
      ∀ b : ℝ → ℝ, ContDiff ℝ 2 b →
      (∀ t, |deriv b t| ≤ 1 ∧ |deriv (deriv b) t| ≤ 1) →
      (∀ t, let p := r • (j (Circle.exp t).val + b t • n)
        p ∈ S ∧ r ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * r ∧ ‖surfaceProjection hs p n‖ ≤ 1 / 2) →
      ∀ t s : ℝ, |s - t| < 1 / 64 →
        |deriv (deriv b) s - deriv (deriv b) t| ≤ 2000 * (C + 1) * Real.sqrt |s - t|)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R ∈ Ioo (0 : ℝ) 1, surface_critical S 0 R (fun y : E3 => ‖y‖ ^ 2 / 2) = ∅ ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * r < R ∧
      ∃ n : E3, ‖n‖ = 1 ∧
        (∀ z ∈ S, ‖z‖ ≤ 2 * r → |⟪z, n⟫| ≤ ε * r ∧
          (r / 2 ≤ ‖z‖ → ‖surfaceProjection hs z n‖ ≤ ε / 4)) ∧
        ∀ B : Set E3,
        B ⊆ S ∩ sphere (0 : E3) (r / 2) → IsCompact B → IsConnected B →
        (∀ x ∈ B, B ∈ 𝓝[S ∩ sphere (0 : E3) (r / 2)] x) →
        let Y := S ∩ {y | ‖y - ⟪y, n⟫ • n‖ = r}
        let C := {z ∈ Y | ‖z‖ ∈ Icc (r / 2) (2 * r) ∧ ∃ x ∈ B, whiteTravel hs R x z}
        ∃ (i : ℂ →ₗᵢ[ℝ] E3) (e : C ≃ₜ Circle) (w : Circle → ℝ),
          (∀ v : E3, ⟪v, n⟫ = 0 ↔ ∃ z, i z = v) ∧ Continuous w ∧
          (∀ u : Circle, (e.symm u).val = r • i u.val + w u • n) ∧
          (∀ u : Circle, |w u| ≤ ε * r) ∧
          let b := fun t => w (Circle.exp t)
          ContDiff ℝ 2 b ∧ (∀ t, |deriv b t| ≤ ε * r ∧ |deriv (deriv b) t| ≤ ε * r) ∧
          ∀ t s : ℝ, |deriv (deriv b) s - deriv (deriv b) t| ≤ ε * r * |s - t| ^ (1 / 4 : ℝ) := by
  obtain ⟨δ, hδ, hδ', hinterp⟩ :=
    white_trace_interpolation (C := 2000 * (C + 1)) (by positivity) hε
  let η := min δ ε
  have hη : 0 < η := lt_min hδ hε
  have hηδ : η ≤ δ := min_le_left _ _
  have hηε : η ≤ ε := min_le_right _ _
  obtain ⟨R, hR, hz, h⟩ := white_end_graph hs hp hdec η hη
  refine ⟨R, hR, hz, ?_⟩
  filter_upwards [htrace, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hR.1))] with r htr hr hr'
  have hr₀ : 0 < r := hr
  have hrR : 2 * r < R := by linarith [show r < R / 2 from hr']
  have hle := mul_le_mul_of_nonneg_right hηε hr₀.le
  obtain ⟨n, hn, hinner, hb⟩ := h r hr₀ hrR
  refine ⟨hrR, n, hn, fun z hS hzu => ⟨(hinner z hS hzu).1.trans hle, fun hzl =>
    ((hinner z hS hzu).2 hzl).trans (by linarith only [hηε])⟩, ?_⟩
  intro B hB hcompact hconn hopen Y A
  obtain ⟨j, e, w, hj, hwc, hw, hw₀, hc, hsmall⟩ := hb B hB hcompact hconn hopen
  refine ⟨j, e, w, hj, hwc, hw, fun u => (hw₀ u).trans hle, hc,
    fun t => ⟨(hsmall t).1.trans hle, (hsmall t).2.trans hle⟩, ?_⟩
  let b := fun t => w (Circle.exp t)
  let a := fun t => r⁻¹ * b t
  have ha : ContDiff ℝ 2 a := contDiff_const.mul hc
  have ha₁ : deriv a = fun t => r⁻¹ * deriv b t := funext fun t =>
    deriv_const_mul _ ((hc.differentiable (by norm_num)) t)
  have ha₂ : deriv (deriv a) = fun t => r⁻¹ * deriv (deriv b) t := by
    rw [ha₁]
    exact funext fun t => deriv_const_mul _ (hc.differentiable_deriv_two t)
  have hdiv {z : ℝ} (hz : |z| ≤ η * r) : |r⁻¹ * z| ≤ δ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr₀), inv_mul_le_iff₀ hr₀]
    exact hz.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hηδ hr₀.le)
  have hjet (t) : |deriv a t| ≤ δ ∧ |deriv (deriv a) t| ≤ δ := by
    rw [ha₂, ha₁]
    exact ⟨hdiv (hsmall t).1, hdiv (hsmall t).2⟩
  have hbd (t) : |deriv a t| ≤ 1 ∧ |deriv (deriv a) t| ≤ 1 :=
    ⟨(hjet t).1.trans hδ', (hjet t).2.trans hδ'⟩
  have hlocal := htr n hn j hj a ha hbd (by
    intro t p
    have he : p = (e.symm (Circle.exp t)).val := by
      rw [hw]
      unfold p a b
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ hr₀.ne']
    have hm : p ∈ A := he.symm ▸ (e.symm (Circle.exp t)).property
    have hl : r ≤ ‖p‖ := by
      rw [← show ‖p - ⟪p,n⟫ • n‖ = r from hm.1.2]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [norm_sub_sq_real, norm_smul ⟪p,n⟫ n, hn, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right]
      nlinarith [sq_nonneg ⟪p,n⟫]
    refine ⟨hm.1.1, hl, hm.2.1.2, ?_⟩
    exact ((hinner p hm.1.1 hm.2.1.2).2 hm.2.1.1).trans (by linarith only [hηδ, hδ']))
  intro t s
  have hu := hinterp (deriv (deriv a)) (fun t => (hjet t).2) hlocal t s
  rw [ha₂, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr₀), inv_mul_le_iff₀ hr₀] at hu
  rw [← mul_assoc, mul_comm r ε] at hu
  exact hu

end RemovableSingularityLean.RemovalCriteria
