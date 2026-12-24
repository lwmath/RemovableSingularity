/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphBasis
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Induced connection and geodesic spray of a scalar graph

§2. The ambient derivative of the lift of a vector with coordinate
derivative a has components (a, p a + q v), where q is the derivative of
the slope along the base curve. Project it onto the tangent graph.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)

/-- Christoffel term acting on a vector when the slope changes at rate q. -/
@[expose] noncomputable def graphConnection (p q : Dual) : E →L[ℝ] E :=
  q.smulRight ((1 + ‖p‖ ^ 2)⁻¹ • (InnerProductSpace.toDual ℝ E).symm p)

theorem graphMetric_graphConnection (p q : Dual) (v w : E) :
    graphMetric p (graphConnection p q v) w = q v * p w := by
  let a := (InnerProductSpace.toDual ℝ E).symm p
  have ha : p a = ‖p‖ ^ 2 := by
    calc
      _ = ⟪a, a⟫ := InnerProductSpace.toDual_symm_apply.symm
      _ = _ := by rw [real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  have h : 0 < 1 + ‖p‖ ^ 2 := by positivity
  simp only [graphMetric, graphConnection, ContinuousLinearMap.smulRight_apply,
    real_inner_smul_left, InnerProductSpace.toDual_symm_apply, map_smul, smul_eq_mul]
  rw [ha]
  field_simp

/-- The covariant derivative is the tangential projection of the ambient derivative. -/
theorem graphConnection_projection (p q : Dual) (a v w : E) :
    graphMetric p (a + graphConnection p q v) w = ⟪a, w⟫ + (p a + q v) * p w := by
  have h := graphMetric_graphConnection p q v w
  rw [graphMetric] at h
  rw [graphMetric, inner_add_left, map_add]
  rw [add_mul, add_mul, ← h]
  ring

theorem graphConnection_symmetric {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    graphConnection (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x v) w =
      graphConnection (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x w) v := by
  simp only [graphConnection, ContinuousLinearMap.smulRight_apply,
    hu.isSymmSndFDerivAt (by simp) v w]

theorem contDiff_graphConnection :
    ContDiff ℝ ∞ (fun z : Dual × Dual => graphConnection z.1 z.2) := by
  have ha : ContDiff ℝ ∞ (fun z : Dual × Dual => (InnerProductSpace.toDual ℝ E).symm z.1) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp contDiff_fst
  have hn : ContDiff ℝ ∞ (fun z : Dual × Dual => ‖z.1‖ ^ 2) := by
    simpa only [LinearIsometryEquiv.norm_map] using ha.norm_sq ℝ
  exact contDiff_snd.smulRight
    (((contDiff_const.add hn).inv (fun _ => by positivity)).smul ha)

/-- Coordinate connection matrix along a position and velocity. -/
@[expose] noncomputable def graphGamma (u : E → ℝ) (z : E × E) : E →L[ℝ] E :=
  graphConnection (fderiv ℝ u z.1) (fderiv ℝ (fderiv ℝ u) z.1 z.2)

/-- Geodesic vector field in position-velocity coordinates. -/
@[expose] noncomputable def graphSpray (u : E → ℝ) (z : E × E) : E × E :=
  (z.2, -graphGamma u z z.2)

theorem continuousOn_graphGamma {U : Set E} {u : E → ℝ}
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (graphGamma u) (U ×ˢ univ) := by
  have hp := hu.fderiv_of_isOpen ho (m := 1) (by decide)
  have hh := hp.fderiv_of_isOpen ho (m := 0) (by decide)
  have hf : MapsTo (Prod.fst : E × E → E) (U ×ˢ univ) U := fun _ h => h.1
  exact contDiff_graphConnection.continuous.comp_continuousOn
    ((hp.continuousOn.comp continuousOn_fst hf).prodMk
      ((hh.continuousOn.comp continuousOn_fst hf).clm_apply continuousOn_snd))

theorem continuousOn_graphSpray {U : Set E} {u : E → ℝ}
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (graphSpray u) (U ×ˢ univ) :=
  continuousOn_snd.prodMk ((continuousOn_graphGamma ho hu).clm_apply continuousOn_snd).neg

theorem contDiff_graphSpray {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (graphSpray u) := by
  have hp := hu.fderiv_right (m := ∞) (by simp)
  have hh := hp.fderiv_right (m := ∞) (by simp)
  have hg : ContDiff ℝ ∞ (graphGamma u) :=
    contDiff_graphConnection.comp ((hp.comp contDiff_fst).prodMk
      ((hh.comp contDiff_fst).clm_apply contDiff_snd))
  exact contDiff_snd.prodMk (hg.clm_apply contDiff_snd).neg

end RemovableSingularityLean.LocalGeometry
