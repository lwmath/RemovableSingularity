/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.VerticalEstimates
public import RemovableSingularityLean.RemovalCriteria.ShiftedConvexity
public import RemovableSingularityLean.RemovalCriteria.RadialBarrier
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Positivity

/-!
# Ellipticity of the frozen integrand

§1 and §3. Freeze a point of the manifold and identify
its tangent space with Euclidean space by any linear isometry. Use the
original H1–H3 witness for every center and orthonormal frame.
-/

public section

open Set Filter Topology Bundle
open scoped Bundle ContDiff Manifold RealInnerProductSpace

namespace RemovableSingularityLean.RemovalCriteria

local notation "I₃" => 𝓘(ℝ, E3)

private theorem hessian_linear_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (L : E3 →L[ℝ] E) {n : E3}
    (hc : ContDiffAt ℝ 2 g (L n)) (v w : E3) :
    fderiv ℝ (fderiv ℝ (g ∘ L)) n v w =
      fderiv ℝ (fderiv ℝ g) (L n) (L v) (L w) := by
  have he : fderiv ℝ (g ∘ L) =ᶠ[𝓝 n] fun y => (fderiv ℝ g (L y)).comp L := by
    filter_upwards [L.continuous.continuousAt.eventually (hc.eventually (by norm_num))]
      with y hy
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have hd := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp n L.hasFDerivAt
  have hh := hd.clm_comp (hasFDerivAt_const L n)
  rw [he.fderiv_eq]
  erw [hh.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
    zero_add, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ}

/-- The shift l/2 is valid simultaneously on all tangent spaces. -/
theorem shifted_convex_on_fibers (h : elliptic_integrand G) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ x : N,
      (∀ z, z ≠ 0 → 0 < G x z - l / 2 * ‖z‖) ∧
        ConvexOn ℝ univ (fun z => G x z - l / 2 * ‖z‖) := by
  obtain ⟨l, hl, hl', hb⟩ := h.2.2
  exact ⟨l, hl, hl', fun x => shifted_convex_of_elliptic hl (h.1 x)
    (fun z hz => (h.fiber_contDiffAt x hz).of_le (by norm_num))
    (fun z hz => (hb x z hz).1.1) (fun z hz => (hb x z hz).2.2)⟩

/-- Linear orthonormal coordinates on the frozen tangent space. The
same constants work for all centers, choices of coordinates and frames. -/
theorem frozen_ellipticity (h : elliptic_integrand G) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ (x : N) (i : E3 →ₗᵢ[ℝ] TangentSpace I₃ x),
      let g := G x ∘ i
      (∀ z (t : ℝ), g (t • z) = |t| * g z) ∧ (∀ z, z ≠ 0 → ContDiffAt ℝ 3 g z) ∧
      ∀ n : E3, ‖n‖ = 1 →
        (l ≤ g n ∧ g n ≤ l⁻¹) ∧
        (∀ v, ⟪n, v⟫ = 0 →
          l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) n v v ∧
          fderiv ℝ (fderiv ℝ g) n v v ≤ l⁻¹ * ‖v‖ ^ 2) ∧
        ∀ e : Fin 2 → E3, Orthonormal ℝ e → (∀ j, ⟪n, e j⟫ = 0) →
          frameElliptic l l⁻¹ (frameHessian g n e) := by
  obtain ⟨l, hl, hl', hb⟩ := h.vertical_bounds
  refine ⟨l, hl, hl', fun x i => ?_⟩
  let L : E3 →L[ℝ] TangentSpace I₃ x := i.toContinuousLinearMap
  have hc (z : E3) (hz : z ≠ 0) := h.fiber_contDiffAt x (show i z ≠ 0 from fun he => hz (i.injective (he.trans (map_zero i).symm)))
  refine ⟨fun z t => ?_, fun z hz => (hc z hz).comp z L.contDiff.contDiffAt, fun n hn => ?_⟩
  · simp only [Function.comp_apply, map_smul, h.1]
  obtain ⟨hG, ht, hu⟩ := hb x (i n) ((i.norm_map n).trans hn)
  have he (v : E3) (hv : ⟪n, v⟫ = 0) :
      l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x ∘ L)) n v v ∧
      fderiv ℝ (fderiv ℝ (G x ∘ L)) n v v ≤ l⁻¹ * ‖v‖ ^ 2 := by
    have hh := ht (i v) ((i.inner_map_map n v).trans hv)
    have hh' := (le_abs_self _).trans (hu (i v))
    rw [hessian_linear_pullback L ((hc n (norm_ne_zero_iff.mp
      (hn.trans_ne one_ne_zero))).of_le (by norm_num))]
    rw [i.norm_map] at hh hh'
    exact ⟨hh, hh'⟩
  exact ⟨hG, he, fun _ ho ht => frameElliptic_of_hessian ho ht he⟩

open Matrix WithLp

/-- Apply the slab estimate in the coordinates of any frozen fiber.
In particular its constant is independent of the center. -/
theorem frozen_slab (h : elliptic_integrand G) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : N) (i : E3 →ₗᵢ[ℝ] TangentSpace I₃ x),
      let g := G x ∘ i
      ∀ n e : E3, ‖n‖ = 1 → ‖e‖ = 1 →
        c * ‖toLp 2 (ofLp n ⨯₃ ofLp e)‖ ^ 2 ≤ g n * g e - fderiv ℝ g e n * fderiv ℝ g n e ∧
        g n * g e - fderiv ℝ g e n * fderiv ℝ g n e ≤ (2 - c) * g n * g e := by
  obtain ⟨l, hl, _, hb⟩ := frozen_ellipticity h
  refine ⟨min ((l / 2) ^ 2 / 2) ((l / 2) / l⁻¹), lt_min (by positivity) (by positivity),
    fun x i n e hn he => ?_⟩
  obtain ⟨hh, hc, hq⟩ := hb x i
  exact slab_of_elliptic hl hh (fun z hz => (hc z hz).of_le (by norm_num))
    (fun z hz => (hq z hz).1) (fun z hz w hw => ((hq z hz).2.1 w hw).1) hn he

end RemovableSingularityLean.RemovalCriteria
