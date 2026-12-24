/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.FlowComparison
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Spatial derivative of the limiting flow

§2. At fixed time, identify the prescribed uniform limit of
the spatial differentials on an open patch. The comparison of integral
curves supplies convergence of the maps themselves.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {l : Filter ι} [l.NeBot]
  {V : E → E} {W : ι → E → E} {Φ : ι → ℝ → E → E} {Ψ : ℝ → E → E}
  {K U : Set E} {C T t : ℝ} {D : E → E →L[ℝ] E}

/-- If the spatial differentials of the approximating flows converge
uniformly at time t, their limit is exactly the differential of the
solution map at t. No continuity of the solution map or of D is assumed. -/
theorem flow_spatial_limit_of_uniform_fderiv
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hlim : TendstoUniformlyOn W V l K)
    (h0 : ∀ i, ∀ x ∈ K, Φ i 0 x = x)
    (hW : ∀ i, ∀ x ∈ K, HasDerivAt (fun r => Φ i r x) (W i x) 0)
    (hlaw : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      ∀ᶠ r in 𝓝 (0 : ℝ), Φ i (τ - r) (Φ i r x) = Φ i τ x)
    (hd : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      DifferentiableAt ℝ (Function.uncurry (Φ i)) (τ, x))
    (hb : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K, ‖fderiv ℝ (Φ i τ) x‖ ≤ C)
    (hU : IsOpen U) (ht : t ∈ Icc (-T) T)
    (hinit : ∀ x ∈ U, Ψ 0 x = x)
    (hz : ∀ x ∈ U, IsIntegralCurveOn (fun s => Ψ s x) (fun _ => V) (Icc (-T) T))
    (hk : ∀ x ∈ U, MapsTo (fun s => Ψ s x) (Icc (-T) T) K)
    (hs : ∀ i, ContDiffOn ℝ 1 (Φ i t) U)
    (hD : TendstoUniformlyOn (fun i => fderiv ℝ (Φ i t)) D l U) :
    TendstoUniformlyOn (fun i => Φ i t) (Ψ t) l U ∧
    (∀ x ∈ U, HasFDerivAt (Ψ t) (D x) x) ∧ ContDiffOn ℝ 1 (Ψ t) U := by
  have hu := tendstoUniformlyOn_flow_of_tendstoUniformlyOn_field hC hT hlim h0 hW hlaw hd hb
  have hflow : TendstoUniformlyOn (fun i => Φ i t) (Ψ t) l U := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi x hx
    simpa only [hinit x hx] using
      hi (fun s => Ψ s x, t) ⟨⟨hz x hx, hk x hx⟩, ht⟩
  have hderiv (x : E) (hx : x ∈ U) : HasFDerivAt (Ψ t) (D x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hU hD
      (fun i y hy => ((hs i).differentiableOn_one.differentiableAt
        (hU.mem_nhds hy)).hasFDerivAt)
      (fun _ hy => hflow.tendsto_at hy) hx
  have hc : ContinuousOn D U := hD.continuousOn
    (Eventually.of_forall fun i => (hs i).continuousOn_fderiv_of_isOpen hU le_rfl).frequently
  refine ⟨hflow, hderiv, ?_⟩
  exact (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
    hU.uniqueDiffOn).mpr ⟨by simp, D, contDiffOn_zero.mpr hc,
      fun x hx => (hderiv x hx).hasFDerivWithinAt⟩

end RemovableSingularityLean.LocalGeometry
