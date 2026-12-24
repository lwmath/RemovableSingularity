/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphSprayLimit
public import RemovableSingularityLean.LocalGeometry.GraphShape
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Covariant Jacobi data in graph coordinates

§2. Replace the variation of coordinate velocity
by the covariant derivative of the position variation. The resulting pair
satisfies a linear system with continuous coefficients on a C² graph.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Position variation and its covariant derivative in graph coordinates. -/
@[expose] noncomputable def polarCovariantPair (u : E → ℝ) (z w : E × E) : E × E :=
  (w.1, w.2 + graphGamma u z w.1)

/-- First-order Jacobi system for a unit-speed ray on a graph surface.
Both components use the same coordinate frame. -/
@[expose] noncomputable def polarSystem (u : E → ℝ) (z : E × E) : E × E →L[ℝ] E × E :=
  let X := ContinuousLinearMap.fst ℝ E E
  let Y := ContinuousLinearMap.snd ℝ E E
  let G := graphGamma u z
  let p := fderiv ℝ u z.1
  let K := graphGauss p (fderiv ℝ (fderiv ℝ u) z.1)
  let B := (graphMetricForm p z.2).smulRight z.2
  (Y - G.comp X).prod (-(G.comp Y) - K • (X - B.comp X))

theorem polarSystem_apply (u : E → ℝ) (z w : E × E) :
    polarSystem u z w = (w.2 - graphGamma u z w.1, -(graphGamma u z w.2) -
      graphGauss (fderiv ℝ u z.1) (fderiv ℝ (fderiv ℝ u) z.1) •
        (w.1 - graphMetric (fderiv ℝ u z.1) z.2 w.1 • z.2)) := rfl

/-- Continuity of the full operator along any continuous curve in the graph chart. -/
theorem continuousOn_polarSystem {u : E → ℝ} {U : Set E} {I : Set ℝ} {c : ℝ → E × E}
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hc : ContinuousOn c I)
    (hm : ∀ t ∈ I, (c t).1 ∈ U) :
    ContinuousOn (fun s => polarSystem u (c s)) I := by
  have h : MapsTo c I (U ×ˢ univ) := fun t ht => ⟨hm t ht, mem_univ _⟩
  have hg := (continuousOn_graphGamma ho hu).comp hc h
  have hj := (continuousOn_graphJet ho (Subset.refl _) hu).comp hc h
  have hk := continuous_graphGauss.comp_continuousOn hj.fst
  have hp := (contDiff_graphMetricForm.continuous.comp_continuousOn hj.fst.fst).clm_apply hc.snd
  have hb := ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp_continuousOn hp).clm_apply hc.snd
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
    ((continuousOn_const.sub (hg.clm_comp continuousOn_const)).prodMk
      ((hg.clm_comp continuousOn_const).neg.sub
        (hk.smul (continuousOn_const.sub (hb.clm_comp continuousOn_const)))))

end RemovableSingularityLean.LocalGeometry
