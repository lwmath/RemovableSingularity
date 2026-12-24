/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphBasis
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Jacobi data and coordinate variations on a graph

§2. Let `P` map frame components to graph coordinates and `G` be the
connection operator at the current velocity. The covariant derivative of a variation
with coordinate position `a` and velocity `b` has coordinates `b + G a`. This gives two
mutually inverse changes of variables for an orthonormal frame. Both formulas depend
continuously in operator norm on their coefficients.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem continuous_pairLinear {X : Type*} [TopologicalSpace X]
    {A B : X → E × E →L[ℝ] E} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x => (A x).prod (B x)) :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hA.prodMk hB)

/-- Convert a Jacobi field and its covariant derivative in frame components to the
variation of coordinate position and velocity. -/
@[expose] noncomputable def graphFrameOut (P G : E →L[ℝ] E) : E × E →L[ℝ] E × E :=
  let A := P.comp (ContinuousLinearMap.fst ℝ E E)
  A.prod (P.comp (ContinuousLinearMap.snd ℝ E E) - G.comp A)

theorem graphFrameOut_apply (P G : E →L[ℝ] E) (z : E × E) :
    graphFrameOut P G z = (P z.1, P z.2 - G (P z.1)) := rfl

theorem continuous_graphFrameOut :
    Continuous (fun q : (E →L[ℝ] E) × (E →L[ℝ] E) => graphFrameOut q.1 q.2) := by
  unfold graphFrameOut
  exact continuous_pairLinear (continuous_fst.clm_comp continuous_const)
    ((continuous_fst.clm_comp continuous_const).sub
      (continuous_snd.clm_comp (continuous_fst.clm_comp continuous_const)))

variable [FiniteDimensional ℝ E]

/-- Convert coordinate variations to the frame components of the Jacobi field and its
covariant derivative, using the metric adjoint of the frame. -/
@[expose] noncomputable def graphFrameIn (p : E →L[ℝ] ℝ) (P G : E →L[ℝ] E) :
    E × E →L[ℝ] E × E :=
  let Q := graphFrameInv p P
  let A := ContinuousLinearMap.fst ℝ E E
  (Q.comp A).prod (Q.comp (ContinuousLinearMap.snd ℝ E E + G.comp A))

theorem graphFrameIn_apply (p : E →L[ℝ] ℝ) (P G : E →L[ℝ] E) (z : E × E) :
    graphFrameIn p P G z =
      (graphFrameInv p P z.1, graphFrameInv p P (z.2 + G z.1)) := rfl

theorem continuous_graphFrameIn :
    Continuous (fun q : (E →L[ℝ] ℝ) × (E →L[ℝ] E) × (E →L[ℝ] E) =>
      graphFrameIn q.1 q.2.1 q.2.2) := by
  have hQ : Continuous (fun q : (E →L[ℝ] ℝ) × (E →L[ℝ] E) × (E →L[ℝ] E) =>
      graphFrameInv q.1 q.2.1) :=
    continuous_graphFrameInv.comp (continuous_fst.prodMk continuous_snd.fst)
  unfold graphFrameIn
  exact continuous_pairLinear (hQ.clm_comp continuous_const)
    (hQ.clm_comp (continuous_const.add (continuous_snd.snd.clm_comp continuous_const)))

variable {p : E →L[ℝ] ℝ} {P : E →L[ℝ] E}

theorem graphFrameIn_out (h : ∀ v w, graphMetric p (P v) (P w) = ⟪v, w⟫)
    (G : E →L[ℝ] E) (z : E × E) : graphFrameIn p P G (graphFrameOut P G z) = z := by
  simp only [graphFrameIn_apply, graphFrameOut_apply, sub_add_cancel, graphFrameInv_left h]

theorem graphFrameOut_in (h : ∀ v w, graphMetric p (P v) (P w) = ⟪v, w⟫)
    (G : E →L[ℝ] E) (z : E × E) : graphFrameOut P G (graphFrameIn p P G z) = z := by
  simp only [graphFrameIn_apply, graphFrameOut_apply, graphFrameInv_right h, add_sub_cancel_right]

end RemovableSingularityLean.LocalGeometry
