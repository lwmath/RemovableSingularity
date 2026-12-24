/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionAreaBase
public import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Velocity of lifted radial segments and their normals

§2 and §3. The tangent derivative of the oriented local normal
has operator norm bounded by the geometric Hilbert–Schmidt curvature.
A radial lift in the good projection region therefore has controlled
speed both in the ambient space and in normal space.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {S : Set E3} {x n v : E3} {f : E3 → ℝ} {i : Plane →ₗᵢ[ℝ] E3}

local notation "Q" => i.toContinuousLinearMap.adjoint

private theorem norm_le_columns (L : E3 →L[ℝ] E3) (v : E3) :
    ‖L v‖ ≤ √(∑ j, ‖L (b₃ j)‖ ^ 2) * ‖v‖ := by
  calc
    ‖L v‖ = ‖∑ j, ⟪b₃ j, v⟫ • L (b₃ j)‖ := by
      have hs : L (∑ j, ⟪b₃ j, v⟫ • b₃ j) = ∑ j, ⟪b₃ j, v⟫ • L (b₃ j) := by
        rw [map_sum]
        simp only [map_smul]
      rw [← hs, (b₃).sum_repr']
    _ ≤ ∑ j, ‖⟪b₃ j, v⟫ • L (b₃ j)‖ := norm_sum_le _ _
    _ = ∑ j, ‖L (b₃ j)‖ * |⟪b₃ j, v⟫| := by
      simp only [norm_smul, Real.norm_eq_abs, mul_comm]
    _ ≤ _ := by
      have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun j => ‖L (b₃ j)‖) (fun j => |⟪b₃ j, v⟫|)
      simpa only [sq_abs, (b₃).sum_sq_inner_right, Real.sqrt_sq (norm_nonneg _)] using hh

/-- The derivative of the normal in any regular defining equation is
bounded on the tangent plane by the norm of the second fundamental form. -/
theorem norm_normal_deriv_le_curvature (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) (hv : fderiv ℝ f x v = 0) :
    ‖fderiv ℝ (gapLocalNormal f) x v‖ ≤ gapBaseCurvature S x * ‖v‖ := by
  let d := gapLocalNormal f
  let L := fderivWithin ℝ d S x
  let P := ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (d x)).smulRight (d x)
  obtain ⟨m, φ, h⟩ := exists_normal_chart hs hx
  obtain ⟨ν, _, hν, hu, ht⟩ := h.oriented_normal hs
  have hd := hν.differentiableAt one_ne_zero
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : gapBaseCurvature S x ^ 2 = ∑ j, ‖L.comp P (b₃ j)‖ ^ 2 :=
    (h.gapBaseCurvature_sq hs hu.self_of_nhds hd ht b).trans
      (h.sum_normalMatrix_sq_of_equation hu.self_of_nhds hd ht hf b)
  obtain ⟨hc, _, _, hker⟩ := (gap_local_normal_eventually hf).self_of_nhds
  have hp : P v = v := by
    change v - ⟪gapLocalNormal f x, v⟫ • gapLocalNormal f x = v
    rw [(hker v).mp hv, zero_smul, sub_zero]
  have hv' : L v = fderiv ℝ d x v := by
    obtain ⟨a, ha⟩ := (h.tangent hf v).mp hv
    have hφ := (h.2.2.1.differentiableAt (by norm_num)).hasFDerivAt
    have hD : DifferentiableAt ℝ d x := hc.differentiableAt one_ne_zero
    have hL : HasFDerivWithinAt d L S x := hD.differentiableWithinAt.hasFDerivWithinAt
    have h₁ := hL.comp_hasFDerivAt_of_eq 0 hφ h.2.2.2.1 h.2.1.symm
    have h₂ := hD.hasFDerivAt.hasFDerivWithinAt.comp_hasFDerivAt_of_eq 0
      hφ h.2.2.2.1 h.2.1.symm
    rw [← ha]
    exact DFunLike.congr_fun (h₁.unique h₂) a
  have hb := norm_le_columns (L.comp P) v
  rw [← he, Real.sqrt_sq (show 0 ≤ gapBaseCurvature S x from Real.sqrt_nonneg _), ContinuousLinearMap.comp_apply, hp, hv'] at hb
  exact hb

/-- A continuous lift of a radial segment is differentiable. At every
point, even an endpoint, its speed is at most twice the projected speed,
and the speed of a local normal is at most four times the projected
speed under the normalized curvature bound. -/
theorem white_radial_lift_speed {γ : ℝ → E3} {a : Plane} {t : ℝ} {D : Set ℝ}
    (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (ht : t ∈ D) (hγ : ContinuousWithinAt γ D t)
    (hpath : ∀ u ∈ D, γ u ∈ S ∧ Q (γ u) = u • a)
    (hf : defines_surface_at 2 f S (γ t))
    (hclose : ‖n - gapLocalNormal f (γ t)‖ < 1 / 2)
    (hk : gapBaseCurvature S (γ t) ≤ 2) :
    ∃ v w : E3, HasDerivWithinAt γ v D t ∧
      HasDerivWithinAt (gapLocalNormal f ∘ γ) w D t ∧
      ‖v‖ ≤ 2 * ‖a‖ ∧ ‖w‖ ≤ 4 * ‖a‖ := by
  obtain ⟨hx, hq⟩ := hpath t ht
  have hN := gap_local_normal_eventually hf
  have hd := hN.self_of_nhds.1
  obtain ⟨φ, hφ, hleft, hright⟩ := white_local_lift hn hi hx hf hd.continuousAt hclose
    (hN.mono fun _ hy v => (hy.2.2.2 v).mp)
  rw [hq] at hφ hright
  let r := fun u : ℝ => u • a
  let v := fderiv ℝ φ (r t) a
  have hr : HasDerivAt r a t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const a
  have hc : ContDiffAt ℝ 2 φ (r t) := hright.self_of_nhds.1
  have hv : HasDerivAt (φ ∘ r) v t :=
    (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hr
  have he : γ =ᶠ[𝓝[D] t] (φ ∘ r) := by
    filter_upwards [self_mem_nhdsWithin, hγ.eventually hleft] with u hu hl
    have hh := hl (hpath u hu).1
    rw [(hpath u hu).2] at hh
    exact hh.symm
  have hv' : HasDerivWithinAt γ v D t :=
    hv.hasDerivWithinAt.congr_of_eventuallyEq_of_mem he ht
  have hf' : ContDiffAt ℝ 2 f (γ t) := hf.1.contDiffAt
  have hx' : (φ ∘ r) t = γ t := hφ
  have hz : f ∘ (φ ∘ r) =ᶠ[𝓝 t] fun _ => 0 := by
    have hlim : Tendsto (φ ∘ r) (𝓝 t) (𝓝 (γ t)) := by
      simpa only [hx'] using hv.continuousAt.tendsto
    filter_upwards [hlim.eventually hf.2.2, hr.continuousAt.eventually hright] with u hu hu'
    exact hu.mp hu'.2.1
  have hvf : fderiv ℝ f (γ t) v = 0 :=
    ((hf'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq t hv
      hx'.symm).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hz)
  have hvb : ‖v‖ ≤ 2 * ‖a‖ := ((fderiv ℝ φ (r t)).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right hright.self_of_nhds.2.2.2 (norm_nonneg _))
  refine ⟨v, _, hv', (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t hv',
    hvb, ?_⟩
  refine (norm_normal_deriv_le_curvature hs hx hf hvf).trans ?_
  linarith [mul_le_mul_of_nonneg_right hk (norm_nonneg v)]

private theorem normal_eq_of_small_tilt {g : E3 → ℝ}
    (hx : x ∈ S) (hf : defines_surface_at 2 f S x) (hg : defines_surface_at 2 g S x)
    (h₁ : ‖n - gapLocalNormal f x‖ < 1 / 2)
    (h₂ : ‖n - gapLocalNormal g x‖ < 1 / 2) :
    gapLocalNormal f x = gapLocalNormal g x := by
  obtain ⟨_, hu, _, ht⟩ := (gap_local_normal_eventually hf).self_of_nhds
  obtain ⟨_, hv, _, ht'⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hf' : defines_surface_at 1 f S x := ⟨hf.1.of_le (by norm_num), hf.2⟩
  have hg' : defines_surface_at 1 g S x := ⟨hg.1.of_le (by norm_num), hg.2⟩
  have he : gapLocalNormal f x = gapLocalNormal g x ∨
      gapLocalNormal f x = -gapLocalNormal g x := by
    apply hg'.normal_eq_or_eq_neg hf' hx (ν := gapLocalNormal g x) (η := gapLocalNormal f x)
    · exact norm_tangentSpace_vectorSpace.trans hv
    · exact norm_tangentSpace_vectorSpace.trans hu
    · rw [mfderiv_eq_fderiv]
      exact fun v => (ht' v).mp
    · rw [mfderiv_eq_fderiv]
      exact fun v => (ht v).mp
  refine he.resolve_right fun h => ?_
  have hdist := dist_triangle (gapLocalNormal g x) n (gapLocalNormal f x)
  rw [dist_comm (gapLocalNormal g x) n, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    h, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hv] at hdist
  rw [h, sub_neg_eq_add] at h₁
  norm_num at hdist
  linarith

/-- Pairwise displacement estimates on any interval of a radial lift.
Small tilt makes the oriented normal unique, so pointwise choices of
regular defining equations need no continuity assumption. -/
theorem white_radial_lift_control {γ N : ℝ → E3} {a : Plane} {D : Set ℝ}
    (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hD : Convex ℝ D) (hγ : ContinuousOn γ D)
    (hpath : ∀ t ∈ D, γ t ∈ S ∧ Q (γ t) = t • a)
    (hN : ∀ t ∈ D, ∃ f : E3 → ℝ, defines_surface_at 2 f S (γ t) ∧
      N t = gapLocalNormal f (γ t))
    (hclose : ∀ t ∈ D, ‖n - N t‖ < 1 / 2)
    (hk : ∀ t ∈ D, gapBaseCurvature S (γ t) ≤ 2) :
    ∀ s ∈ D, ∀ t ∈ D, ‖γ t - γ s‖ ≤ 2 * ‖a‖ * ‖t - s‖ ∧
      ‖N t - N s‖ ≤ 4 * ‖a‖ * ‖t - s‖ := by
  have hder (t : ℝ) (ht : t ∈ D) :
      ∃ v w : E3, HasDerivWithinAt γ v D t ∧ HasDerivWithinAt N w D t ∧
        ‖v‖ ≤ 2 * ‖a‖ ∧ ‖w‖ ≤ 4 * ‖a‖ := by
    obtain ⟨g, hg, he⟩ := hN t ht
    have hc := hclose t ht
    rw [he] at hc
    obtain ⟨v, w, hv, hw, hvb, hwb⟩ :=
      white_radial_lift_speed hs hn hi ht (hγ t ht) hpath hg hc (hk t ht)
    refine ⟨v, w, hv, hw.congr_of_eventuallyEq_of_mem ?_ ht, hvb, hwb⟩
    have hn' := gap_local_normal_eventually hg
    have hnear : ∀ᶠ z in 𝓝 (γ t), ‖n - gapLocalNormal g z‖ < 1 / 2 :=
      (continuousAt_const.sub hn'.self_of_nhds.1.continuousAt).norm.eventually (gt_mem_nhds hc)
    filter_upwards [self_mem_nhdsWithin, (hγ t ht).eventually hn',
      (hγ t ht).eventually hnear] with z hz hz' hzc
    obtain ⟨f, hf, he'⟩ := hN z hz
    have hc' := hclose z hz
    rw [he'] at hc' ⊢
    exact normal_eq_of_small_tilt (hpath z hz).1 hf hz'.2.2.1 hc' hzc
  choose! v w hv hw hvb hwb using hder
  intro s hs' t ht
  exact ⟨hD.norm_image_sub_le_of_norm_hasDerivWithin_le hv hvb hs' ht,
    hD.norm_image_sub_le_of_norm_hasDerivWithin_le hw hwb hs' ht⟩

end RemovableSingularityLean.RemovalCriteria
