/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteDecay
public import RemovableSingularityLean.RemovalCriteria.WhiteTraceWindow
public import RemovableSingularityLean.RemovalCriteria.WhiteTraceTilt
import RemovableSingularityLean.RemovalCriteria.WhiteTraceHolder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The angular estimate at a regular cylindrical cut

§3. Use the same interior estimate as in the curvature argument,
this time on a disk centered at the chosen point of the trace.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set LocalGeometry FiniteGenus
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : E3) 1
local notation "D" => ball (0 : Plane) (1 / 16)

theorem white_trace_estimate {S : Set E3} {F : E3 → E3 → ℝ} {l C : ℝ}
    (hl : 0 < l) (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (B \ {0}))
    (hp : proper_in S (B \ {0}))
    (hd : Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0))
    (hC : 0 ≤ C) (hest : ∀ (q : E3) (t : ℝ), ‖q‖ < 1 / 4 → 0 < t → t < 1 / 4 →
      ∀ (m : E3) (j : Plane →ₗᵢ[ℝ] E3) (v : Plane → ℝ),
        let L := j.toContinuousLinearMap.adjoint
        let g := fun y => j y + v y • m
        let H := fun z : E3 => ⟪m, z⟫ - v (L z)
        ‖m‖ = 1 → (∀ w, ⟪m, w⟫ = 0 ↔ ∃ z, j z = w) →
        v 0 = 0 → fderiv ℝ v 0 = 0 →
        (∀ y ∈ ball 0 (1 / 16), ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2 ∧ ‖g y‖ ≤ 1 ∧
          (∀ b c : Plane, ‖b‖ = 1 → ‖c‖ = 1 → |fderiv ℝ (fderiv ℝ v) y b c| ≤ 54) ∧
          graphEquationAt (fun z w => F (q + t • z) w) H m (g y)) →
        ∀ y ∈ ball 0 (1 / 32),
          ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) 0‖ ≤ C * Real.sqrt ‖y‖) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : E3, ‖n‖ = 1 →
      ∀ j : ℂ →ₗᵢ[ℝ] E3, (∀ w : E3, ⟪w,n⟫ = 0 ↔ ∃ z, j z = w) →
      ∀ b : ℝ → ℝ, ContDiff ℝ 2 b →
      (∀ t, |deriv b t| ≤ 1 ∧ |deriv (deriv b) t| ≤ 1) →
      (∀ t, let p := r • (j (Circle.exp t).val + b t • n)
        p ∈ S ∧ r ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * r ∧ ‖surfaceProjection hs p n‖ ≤ 1 / 2) →
      ∀ t s : ℝ, |s - t| < 1 / 64 →
        |deriv (deriv b) s - deriv (deriv b) t| ≤ 2000 * (C + 1) * Real.sqrt |s - t| := by
  filter_upwards [white_trace_window hs hp hd] with r h
  obtain ⟨hr, hr', hwindow⟩ := h
  intro n hn j hj b hc hbb hgraph t
  let z := fun a => j (Circle.exp a).val + b a • n
  let p := r • z t
  let α := fun y : E3 => p + r • y
  let T := α ⁻¹' S
  obtain ⟨hpS, hlp, hup, htilt⟩ := hgraph t
  obtain ⟨hpos, hT, h0, hW, hk⟩ := hwindow p hpS hlp hup
  obtain ⟨m, i, v, hm, hi, hv, hdv, hg⟩ := white_scalar_disk hT h0
    (by norm_num : (0 : ℝ) < 1 / 2) hW (fun y hy => (hk y hy).1)
  let g := fun a => i a + v a • m
  have he : min ((1 / 2 : ℝ) / 4) (1 / 16) = 1 / 16 := by norm_num
  rw [he] at hg
  have hnear (a) (ha : a ∈ D) : ∀ᶠ y in 𝓝 a, g y ∈ T :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds ha) fun y hy => (hg y hy).2.2.1.1
  have h0D : (0 : Plane) ∈ D := mem_ball_self (by norm_num)
  have hmn := white_trace_tilt hs hpS hr hn htilt hm hi hv hdv (hg _ h0D).1 (hnear _ h0D)
  have hH (a) (ha : a ∈ D) (v₁ v₂ : Plane) (h₁ : ‖v₁‖ = 1) (h₂ : ‖v₂‖ = 1) :
      |fderiv ℝ (fderiv ℝ v) a v₁ v₂| ≤ 54 := by
    have hu := white_hessian_le_curvature hT hm hi (hg _ ha).1 (hg _ ha).2.1
      (hnear a ha) h₁ h₂
    exact hu.trans ((mul_le_mul_of_nonneg_left (hk _ (hg _ ha).2.2.1).1
      (by norm_num)).trans (by norm_num))
  refine white_trace_holder (T := T) hC hn j hj hc hbb t ?_ hm hmn hi hv hdv ?_
    (hest p r hpos hr hr' m i v hm hi hv hdv ?_)
  · intro s
    change p + r • (z s - z t) ∈ S
    unfold p
    rw [smul_sub, add_sub_cancel]
    exact (hgraph s).1
  · intro a ha
    refine ⟨(hg a ha).1, ?_, (hg a ha).2.2.2.2⟩
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun w hw => ?_
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun u hu => ?_
    rw [Real.norm_eq_abs]
    exact hH a ha w u hw hu
  · intro a ha
    obtain ⟨hu, hdu, hw, hq, hinv⟩ := hg a ha
    refine ⟨hu, hdu, (mem_closedBall_zero_iff.mp hw.2).trans (by norm_num), hH a ha, ?_⟩
    exact white_scalar_equation hl hb hh hf hs hstat hr hm hi hu (hk _ hw).2 (hnear a ha) hq hinv

end RemovableSingularityLean.RemovalCriteria
