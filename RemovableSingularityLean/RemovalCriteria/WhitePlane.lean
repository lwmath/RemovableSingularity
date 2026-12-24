/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteAngle
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import RemovableSingularityLean.RemovalCriteria.WhiteLiftVelocity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Propagating the limiting plane

§3. A squared tilt penalty keeps track of one limiting plane
without orienting the whole surface. Its first variation along any
tangent direction is controlled by the geometric curvature.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

variable {S : Set E3} {hs : embedded_surface S} {x n v w : E3} {c : ℝ}

private theorem tilt_curve (hs : embedded_surface S) (hx : x ∈ S)
    (hn : ‖n‖ = 1) (hv : v = surfaceProjection hs x w) :
    ∃ (γ : ℝ → E3) (a : ℝ), γ 0 = x ∧ HasDerivAt γ v 0 ∧
      (∀ᶠ t in 𝓝 0, γ t ∈ S) ∧
      HasDerivAt (fun t => ‖surfaceProjection hs (γ t) n‖ ^ 2) a 0 ∧
      |a| ≤ 2 * (gapBaseCurvature S x * ‖v‖) := by
  obtain ⟨f, hf⟩ := hs x hx
  have ht : fderiv ℝ f x v = 0 := by
    rw [hv, surfaceProjection_of_equation hs hx hf]
    exact (fderiv ℝ f x).ker.starProjection_apply_mem _
  obtain ⟨m, φ, h⟩ := exists_normal_chart hs hx
  obtain ⟨b, hb⟩ := (h.tangent hf v).mp ht
  let γ := fun t : ℝ => φ (t • b)
  have he : γ 0 = x := by simp [γ, h.2.1]
  have hb' : HasDerivAt (fun t : ℝ => t • b) b 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const b
  have hd : HasDerivAt γ v 0 := by
    have hc := (h.2.2.1.differentiableAt (by norm_num)).hasFDerivAt
    have ht' : HasFDerivAt φ (fderiv ℝ φ 0) ((fun t : ℝ => t • b) 0) := by simpa using hc
    rw [← hb]
    exact ht'.comp_hasDerivAt 0 hb'
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S := by
    have hu : Tendsto (fun t : ℝ => t • b) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using hb'.continuousAt.tendsto
    exact hu.eventually h.2.2.2.1
  let N := gapLocalNormal f
  let u := fderiv ℝ N x v
  have hu : HasDerivAt (N ∘ γ) u 0 := by
    have hN : HasFDerivAt N (fderiv ℝ N x) (γ 0) := by
      rw [he]
      exact ((gap_local_normal_eventually hf).self_of_nhds.1.differentiableAt one_ne_zero).hasFDerivAt
    exact hN.comp_hasDerivAt 0 hd
  have hD := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    (((hasDerivAt_const (0 : ℝ) n).inner ℝ hu).pow 2)
  simp only [Function.comp_apply, he, inner_zero_left, add_zero, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, zero_sub] at hD
  refine ⟨γ, _, he, hd, hm, hD.congr_of_eventuallyEq ?_, ?_⟩
  · have hlim : Tendsto γ (𝓝 0) (𝓝 x) := he ▸ hd.continuousAt
    filter_upwards [hm, hlim.eventually (gap_local_normal_eventually hf)] with t ht' hg
    obtain ⟨ψ, hψ⟩ := normal_chart_of_equation ht' hg.2.2.1 hg.2.1 hg.2.2.2
    change ‖surfaceProjection hs (γ t) n‖ ^ 2 = 1 - ⟪n, gapLocalNormal f (γ t)⟫ ^ 2
    rw [hψ.project hs, norm_sub_sq_real, norm_smul, hn, hg.2.1, Real.norm_eq_abs,
      mul_one, sq_abs, real_inner_smul_right]
    ring
  have h₁ : |⟪n, N x⟫| ≤ 1 := by
    have hn' : ‖N x‖ = 1 := (gap_local_normal_eventually hf).self_of_nhds.2.1
    simpa only [hn, hn', mul_one] using abs_real_inner_le_norm n (N x)
  have h₂ : |⟪n, u⟫| ≤ gapBaseCurvature S x * ‖v‖ := by
    have hb' := abs_real_inner_le_norm n u
    rw [hn, one_mul] at hb'
    exact hb'.trans (norm_normal_deriv_le_curvature hs hx hf ht)
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul (by linarith) h₂ (abs_nonneg _) (by norm_num)

/-- Tangential first variation for the two penalized distance problems.
The path derivative of the unpenalized part is needed only in
the direction of its own tangent gradient. -/
theorem white_tilt_first_variation (hs : embedded_surface S) (hx : x ∈ S)
    (hn : ‖n‖ = 1) (hc : 0 ≤ c) {F : E3 → ℝ}
    (hF : ∀ γ : ℝ → E3, γ 0 = x → HasDerivAt γ (surfaceProjection hs x w) 0 →
      HasDerivAt (F ∘ γ) ⟪w, surfaceProjection hs x w⟫ 0)
    (hmin : IsLocalMinOn (fun z => F z + c * ‖surfaceProjection hs z n‖ ^ 2) S x) :
    ‖surfaceProjection hs x w‖ ≤ 2 * c * gapBaseCurvature S x := by
  let v := surfaceProjection hs x w
  obtain ⟨γ, a, he, hd, hm, hu, ha⟩ := tilt_curve hs hx hn (show v = _ from rfl)
  have hlim : Tendsto γ (𝓝 0) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨he ▸ hd.continuousAt, hm⟩
  have hmi : IsLocalMin (fun t => F (γ t) + c * ‖surfaceProjection hs (γ t) n‖ ^ 2) 0 := by
    filter_upwards [hlim.eventually hmin] with t ht
    simpa only [he] using ht
  have hz := hmi.hasDerivAt_eq_zero ((hF γ he hd).add (hu.const_mul c))
  have hi : ⟪w, v⟫ = ‖v‖ ^ 2 := by
    obtain ⟨f, hf⟩ := hs _ hx
    unfold v
    rw [surfaceProjection_of_equation hs hx hf]
    have h := Submodule.starProjection_inner_eq_zero w _
      ((fderiv ℝ f x).ker.starProjection_apply_mem w)
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
    exact sub_eq_zero.mp h
  rw [hi] at hz
  rcases (norm_nonneg v).eq_or_lt with h | h
  · change ‖v‖ ≤ _
    rw [← h]
    exact mul_nonneg (by positivity) (gapBaseCurvature_nonneg _ _)
  apply le_of_mul_le_mul_right _ h
  have hh := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ha) hc
  change ‖v‖ * ‖v‖ ≤ _
  nlinarith only [hz, hh]

end RemovableSingularityLean.RemovalCriteria
