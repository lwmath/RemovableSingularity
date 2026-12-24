/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JORadial
public import RemovableSingularityLean.LocalGeometry.JOFrame
import RemovableSingularityLean.LocalGeometry.JODrift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-!
# First derivative of scalar anisotropic mean curvature

§2. Differentiate the two contractions along an arbitrary
moving frame first. Under normal motion the radial entries vanish.
The remaining normal derivatives of the coefficients give exactly
the drift term, with the sign of the negative linearization.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}
variable {e A B : Fin 2 → E3} {g : E3} {u : ℝ}

/-- Chain rule with both frame and shape columns moving. -/
theorem jo_curvature_deriv (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    {Z : ℝ → E3 × E3} {E S : ℝ → Fin 2 → E3}
    {d : E3 × E3} {U V : Fin 2 → E3}
    (hz : Z 0 = (x, n)) (he : E 0 = e) (ha : S 0 = A)
    (hd : HasDerivAt Z d 0)
    (hU : ∀ i, HasDerivAt (fun t => E t i) (U i) 0)
    (hV : ∀ i, HasDerivAt (fun t => S t i) (V i) 0) :
    HasDerivAt (fun t => joCurvature F (Z t) (E t) (S t))
      (D (joH F) (x,n) d +
        ∑ i, (D (joP F) (x,n) d (e i) (A i) + joP F (x,n) (U i) (A i) +
          joP F (x,n) (e i) (V i))) 0 := by
  have hp : DifferentiableAt ℝ (joP F) (Z 0) := hz.symm ▸ joP_diff hg
  have hh : DifferentiableAt ℝ (joH F) (Z 0) := hz.symm ▸ joH_diff hg
  have hP := hp.hasFDerivAt.comp_hasDerivAt (l := joP F) 0 hd
  have hH := hh.hasFDerivAt.comp_hasDerivAt (l := joH F) 0 hd
  have ht := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hP.clm_apply (hU i)).clm_apply (hV i)
  simpa only [joCurvature, Function.comp_def, add_apply, he, ha, hz] using! hH.fun_add ht

/-- Conversion of the differentiated contractions into divergence
and potential. The hypotheses on A express tangency and symmetry. -/
theorem jo_normal_derivative_eq (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0)
    (ha : ∀ i, ⟪n, A i⟫ = 0)
    (hs : ∀ i j, ⟪A i, e j⟫ = ⟪A j, e i⟫)
    (u : ℝ) (g : E3) (B : Fin 2 → E3) :
    D (joH F) (x,n) (u • n, -g) +
      (∑ i, (D (joP F) (x,n) (u • n, -g) (e i) (A i) +
        joP F (x,n) (⟪g, e i⟫ • n) (A i) +
        joP F (x,n) (e i)
          (-(B i) - u • (∑ j, ⟪A i, e j⟫ • A j) + ⟪g, A i⟫ • n))) =
        -joJacobi F (x,n) e A u g B := by
  have hd : (u • n, -g) = u • (n, (0 : E3)) - (0, g) := by ext <;> simp
  have hP (v : E3) := joP_radial hg hh.self_of_nhds v
  unfold joJacobi joDiv joQ joR
  rw [jo_drift hg hh hn he ht, ← jo_trace_square hn he ht ha hs]
  simp only [hd, map_sub, map_smul, map_add, map_neg, sub_apply, smul_apply, smul_eq_mul,
    fun v => (hP v).1, fun v => (hP v).2, mul_zero, add_zero, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

end RemovableSingularityLean.LocalGeometry
