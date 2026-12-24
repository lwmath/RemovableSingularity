/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphConnection
public import Mathlib.Analysis.ODE.Basic
public import RemovableSingularityLean.LocalGeometry.GraphTransport
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Parallel orthonormal frames on C² graphs

§2. Solve the coordinate parallel transport equation along any
C¹ curve. Differentiating the pullback metric shows directly that this
transport is isometric, including at a zero of the velocity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)

local notation "EndE" => E →L[ℝ] E

theorem hasDerivWithinAt_graphMetric_parallel {p : ℝ → Dual} {q : Dual} {t : ℝ}
    {a b : ℝ → E} {s : Set ℝ} (hp : HasDerivWithinAt p q s t)
    (ha : HasDerivWithinAt a (-(graphConnection (p t) q) (a t)) s t)
    (hb : HasDerivWithinAt b (-(graphConnection (p t) q) (b t)) s t) :
    HasDerivWithinAt (fun r => graphMetric (p r) (a r) (b r)) 0 s t := by
  refine ((ha.inner ℝ hb).add ((hp.clm_apply ha).mul (hp.clm_apply hb))).congr_deriv ?_
  have h₁ := graphMetric_graphConnection (p t) q (a t) (b t)
  have h₂ := graphMetric_graphConnection (p t) q (b t) (a t)
  rw [graphMetric] at h₁ h₂
  rw [inner_neg_right, inner_neg_left, real_inner_comm _ (a t), map_neg, map_neg]
  linarith only [h₁, h₂]

/-- A parallel frame is determined by the canonical orthonormal frame at time zero
and the transport equation. The isometry property is a consequence. -/
@[expose] def IsGraphParallel (u : E → ℝ) (z : ℝ → E × E) (P : ℝ → EndE) (T : ℝ) : Prop :=
  P 0 = graphBasis (fderiv ℝ u (z 0).1) ∧
  ∀ t ∈ Icc (-T) T, HasDerivAt P ((-graphGamma u (z t)).comp (P t)) t

variable {U : Set E} {u : E → ℝ} {z : ℝ → E × E} {P : ℝ → E →L[ℝ] E} {T : ℝ}
local notation "I" => Icc (-T) T

theorem exists_graph_parallel (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hT : 0 ≤ T)
    (hz : ContinuousOn z I) (hm : ∀ t ∈ I, (z t).1 ∈ U) :
    ∃ P : ℝ → EndE, IsGraphParallel u z P T :=
  exists_graph_transport hT
    ((continuousOn_graphGamma ho hu).comp hz (fun t ht => ⟨hm t ht, mem_univ _⟩)).neg
    (graphBasis (fderiv ℝ u (z 0).1))

theorem IsGraphParallel.continuousOn (hP : IsGraphParallel u z P T) :
    ContinuousOn P I :=
  fun t ht => (hP.2 t ht).continuousAt.continuousWithinAt

theorem IsGraphParallel.isometry (hP : IsGraphParallel u z P T)
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hm : ∀ t ∈ I, (z t).1 ∈ U)
    (hv : ∀ t ∈ I, HasDerivWithinAt (fun s => (z s).1) (z t).2 I t)
    {t : ℝ} (ht : t ∈ I) (a b : E) :
    graphMetric (fderiv ℝ u (z t).1) (P t a) (P t b) = ⟪a, b⟫ := by
  let g := fun s => graphMetric (fderiv ℝ u (z s).1) (P s a) (P s b)
  have hd (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt g 0 I s := by
    have hp := ((hu.fderiv_of_isOpen ho (m := 1) (by decide)).contDiffAt
      (ho.mem_nhds (hm s hs))).differentiableAt one_ne_zero
    have h (v : E) : HasDerivAt (fun r => P r v) (-(graphGamma u (z s)) (P s v)) s := by
      simpa only [ContinuousLinearMap.comp_apply, neg_apply,
        map_zero, add_zero] using (hP.2 s hs).clm_apply (hasDerivAt_const s v)
    exact hasDerivWithinAt_graphMetric_parallel (hp.hasFDerivAt.comp_hasDerivWithinAt s (hv s hs))
      (h a).hasDerivWithinAt (h b).hasDerivWithinAt
  have ht₀ : (0 : ℝ) ∈ I := by
    have h := ht.1.trans ht.2
    exact ⟨by linarith, by linarith⟩
  have he : g t = g 0 := by
    have h := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun _ => 0) (C := 0)
      hd (fun _ _ => le_of_eq norm_zero) ht₀ ht
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h
  exact he.trans (by simp only [g, hP.1, graphMetric_graphBasis])

/-- Frames for the actual integral curves of the graph spray. Only the
within-interval derivative of the curve is needed at either endpoint. -/
theorem exists_graph_parallel_geodesic (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hT : 0 ≤ T) (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I)
    (hm : ∀ t ∈ I, (z t).1 ∈ U) :
    ∃ P : ℝ → EndE, IsGraphParallel u z P T ∧
      ∀ t ∈ I, ∀ a b, graphMetric (fderiv ℝ u (z t).1) (P t a) (P t b) = ⟪a, b⟫ := by
  obtain ⟨P, hP⟩ := exists_graph_parallel ho hu hT
    (z := z) (fun t ht => (hz t ht).continuousWithinAt) hm
  refine ⟨P, hP, fun _ ht => hP.isometry ho hu hm ?_ ht⟩
  exact fun s hs => (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)

end RemovableSingularityLean.LocalGeometry
