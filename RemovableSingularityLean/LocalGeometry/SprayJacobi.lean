/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SprayLinearization
public import RemovableSingularityLean.LocalGeometry.GraphVariation
public import RemovableSingularityLean.LocalGeometry.SurfaceGauss
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel

/-!
# The Jacobi equation in position and velocity coordinates

§2. Differentiate the coordinate changes along the actual curve.
The first component is the position variation. The connection correction in
the second component converts the parallel-frame system to the linearized spray.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)

variable {u : E → ℝ} {T : ℝ} {z : ℝ → E × E} {P : ℝ → E →L[ℝ] E}
  {Z : ℝ → E × E →L[ℝ] E × E}
local notation "I" => Icc (-T) T

private theorem graph_velocity_cancel (u : E → ℝ) (x v j y a : E)
    (ha : a = graphGammaBase u x j v v - graphGammaBase u x v v j +
      graphGamma u (x, j) (graphGamma u (x, v) v) -
        graphGamma u (x, v) (graphGamma u (x, v) j)) :
    let G := graphGamma u (x, v)
    let b := y - G j
    (-G y) + -a - (graphGammaBase u x v v j + graphGamma u (x, j) (-G v) + G b) =
      -(graphGammaBase u x j v v + G b + G b) := by
  simp only [ha, map_neg, map_sub]
  abel

private theorem hasDerivWithinAt_graphVariation_of_curvature (hu : ContDiff ℝ ∞ u)
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I) (hp : IsGraphParallel u z P T)
    (hj : IsGraphJacobi u z P Z T) (w : E × E) {t : ℝ} (ht : t ∈ I)
    (ha : ∀ a : E,
      let j := P t a
      let x := (z t).1
      let v := (z t).2
      let G := graphGamma u (z t)
      P t (graphCurvatureMatrix u (z t) (P t) a) =
        graphGammaBase u x j v v - graphGammaBase u x v v j +
          graphGamma u (x, j) (G v) - G (G j)) :
    HasDerivWithinAt (fun s => graphVariation u z P Z s w)
      (fderiv ℝ (graphSpray u) (z t) (graphVariation u z P Z t w)) I t := by
  let X := fun s => (Z s w).1
  let Y := fun s => (Z s w).2
  let j := fun s => P s (X s)
  let y := fun s => P s (Y s)
  let G := fun s => graphGamma u (z s)
  let b := fun s => y s - G s (j s)
  let A := graphCurvatureMatrix u (z t) (P t)
  have he (s : ℝ) : graphVariation u z P Z s w = (j s, b s) := rfl
  have hx : HasDerivWithinAt (fun s => (z s).1) (z t).2 I t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have hv : HasDerivWithinAt (fun s => (z s).2) (-(G t) (z t).2) I t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have h₁ : HasDerivAt j (b t) t := hasDerivAt_graphFromFrame hp ht (hj.2.1 w t ht)
  have h₂ : HasDerivAt y (-(G t) (y t) + -(P t) (A (X t))) t := by
    refine ((hp.2 t ht).clm_apply (hj.2.2 w t ht)).congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, neg_apply, map_neg]
  have h₃ := hasDerivWithinAt_graphGamma_apply hu hx hv h₁.hasDerivWithinAt
  simp only [he]
  rw [show z t = ((z t).1, (z t).2) from rfl, fderiv_graphSpray hu]
  refine h₁.hasDerivWithinAt.prodMk ((h₂.hasDerivWithinAt.sub h₃).congr_deriv ?_)
  exact graph_velocity_cancel u (z t).1 (z t).2 (j t) (y t) _ (ha (X t))

/-- In dimension two the Jacobi map satisfies the actual variational
equation of the smooth graph spray, including at a stationary point. -/
theorem hasDerivWithinAt_graphVariation (hd : Module.finrank ℝ E = 2)
    (hu : ContDiff ℝ ∞ u) (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I)
    (hp : IsGraphParallel u z P T) (hj : IsGraphJacobi u z P Z T)
    (w : E × E) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => graphVariation u z P Z s w)
      (fderiv ℝ (graphSpray u) (z t) (graphVariation u z P Z t w)) I t := by
  have hP := hp.isometry isOpen_univ ((hu.of_le (by simp)).contDiffOn)
    (fun _ _ => mem_univ _) (fun s hs =>
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)) ht
  apply hasDerivWithinAt_graphVariation_of_curvature hu hz hp hj w ht
  intro a
  exact (graph_curvature_identity hd
    (hu.contDiffAt (x := (z t).1) |>.isSymmSndFDerivAt (by simp)) hP (z t).2 a).trans
    (graphGamma_curvature hu (z t).1 (z t).2 (P t a)).symm

end RemovableSingularityLean.LocalGeometry
