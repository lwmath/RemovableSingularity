/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartIntegrand
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth

/-!
# Christoffel symbols of the chart metric

§2. Lowering the output index with the metric gives the
three directional derivatives of the metric in the Koszul formula. Raising
it again produces a C³ family of bilinear maps with uniform operator norm
bounds on compact subcharts.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set

private theorem contDiffAt_bilinear_flip {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E3 → V →L[ℝ] V →L[ℝ] V} {y : E3} (h : ContDiffAt ℝ 3 f y) :
    ContDiffAt ℝ 3 (fun z => (f z).flip) y := by
  exact (ContinuousLinearMap.flipₗᵢ ℝ V V V).contDiff.contDiffAt.comp y h

private theorem contDiffAt_connectionFormula {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {D : E3 → V →L[ℝ] V →L[ℝ] V} {g : E3 → V →L[ℝ] V}
    {y : E3} (A : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V) (hD : ContDiffAt ℝ 3 D y)
    (hg : ContDiffAt ℝ 3 g y) :
    ContDiffAt ℝ 3 (fun z => (2 : ℝ)⁻¹ • (ContinuousLinearMap.compL ℝ V V V (g z) ∘L
      (D z + (A ∘L D z).flip - (A ∘L (D z).flip)))) y := by
  have hleft := (ContinuousLinearMap.compL ℝ V V V).contDiff.contDiffAt.comp y hg
  have hA := (contDiffAt_const (𝕜 := ℝ) (n := 3) (x := y) (c := A))
  have hright := (hD.add (contDiffAt_bilinear_flip (hA.clm_comp hD))).sub
    (hA.clm_comp (contDiffAt_bilinear_flip hD))
  exact (contDiffAt_const (c := (2 : ℝ)⁻¹)).smul (hleft.clm_comp hright)

private theorem bounded_bilinear_family {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E3 → V →L[ℝ] V →L[ℝ] V} {k : Set E3} (hk : IsCompact k) (hc : ContinuousOn f k) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ k, ‖f y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (f := f) hc
  exact ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _),
    fun y hy => (hC y hy).trans (le_max_left _ _)⟩

open Bundle
open scoped Bundle ContDiff Manifold RealInnerProductSpace

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]

/-- The Christoffel bilinear map, with the differentiating direction first. -/
@[expose] noncomputable def chartConnection (e : OpenPartialHomeomorph N E3) (y : E3) :
    E3 →L[ℝ] E3 →L[ℝ] E3 :=
  let D := fderiv ℝ (chartMetric e) y
  let A : (E3 →L[ℝ] E3) →L[ℝ] E3 →L[ℝ] E3 :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.compL ℝ E3 E3 E3 (chartMetric e y).inverse ∘L
    (D + (A ∘L D).flip - (A ∘L D.flip)))

theorem chartConnection_apply (e : OpenPartialHomeomorph N E3) (y u v : E3) :
    let D := fderiv ℝ (chartMetric e) y
    chartConnection e y u v = (2 : ℝ)⁻¹ • (chartMetric e y).inverse
      (D u v + (D v).adjoint u - (D.flip u).adjoint v) := by
  rfl

variable {e : OpenPartialHomeomorph N E3}
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)

include he hs

/-- Pair the connection coefficients with a third coordinate direction. -/
theorem inner_chartConnection {y : E3} (hy : y ∈ e.target) (u v w : E3) :
    let D := fderiv ℝ (chartMetric e) y
    ⟪chartLift e y (chartConnection e y u v), chartLift e y w⟫ =
      (⟪D u v, w⟫ + ⟪D v w, u⟫ - ⟪D w u, v⟫) / 2 := by
  intro D
  rw [← inner_chartMetric, chartConnection_apply, map_smul,
    (chartMetric_isInvertible he hs hy).self_apply_inverse, real_inner_smul_left,
    inner_sub_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.flip_apply,
    real_inner_comm u, real_inner_comm v, div_eq_inv_mul]

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

/-- The original metric has four derivatives. Its Christoffel symbols retain three. -/
theorem contDiffAt_chartConnection {y : E3} (hy : y ∈ e.target) :
    ContDiffAt ℝ 3 (chartConnection e) y := by
  let A : (E3 →L[ℝ] E3) →L[ℝ] E3 →L[ℝ] E3 :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ContDiffAt ℝ 3 (fderiv ℝ (chartMetric e)) y :=
    (contDiffAt_chartMetric hs hy).fderiv_right (by decide)
  have hg := (contDiffAt_chartMetric_inverse he hs hy).of_le (m := 3) (by decide)
  exact contDiffAt_connectionFormula A hD hg

/-- The connection coefficients are uniformly bounded on a compact subchart. -/
theorem chartConnection_bound {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ e.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ k, ‖chartConnection e y‖ ≤ C := by
  have hc : ContinuousOn (chartConnection e) k :=
    fun _ hy => (contDiffAt_chartConnection he hs (hsub hy)).continuousAt.continuousWithinAt
  exact bounded_bilinear_family hk hc

end RemovableSingularityLean.LocalGeometry

end
