/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHFactors
public import RemovableSingularityLean.LocalGeometry.NHDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entries of the weak normal height calculation

§2. The same decomposition holds for all test directions
and both possible orderings of the graphs.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- Classical first derivatives used before the weak product rule. -/
@[expose] def nhPoint (u v t : E → ℝ) (N : E → E) (a : E → ℝ) (H K b : ℝ) (x : E) : Prop :=
  let g := fun y => t y • N y
  let z := x + g x
  ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 v x ∧ ContDiffAt ℝ 2 v z ∧
  ContDiffAt ℝ 1 t x ∧ ContDiffAt ℝ 1 N x ∧ ContDiffAt ℝ 1 a x ∧
  ‖N x‖ ≤ 1 ∧ ‖D N x‖ ≤ H ∧ ‖D a x‖ ≤ H ∧ ‖D (D v) z‖ ≤ H ∧ ‖D v z‖ ≤ 1 ∧
  ‖D v z - D u x‖ ≤ (H*K+K)*b ∧ 1/2 ≤ a x - D v z (N x) ∧
  ‖D g x‖ ≤ K*b ∧ ‖t x‖ ≤ K*b ∧ ‖D t x‖ ≤ K*b ∧
  (∀ᶠ y in 𝓝 x, u y + t y * a y = v (y + g y))

theorem nh_point {H K b : ℝ} {u v t a : E → ℝ} {N : E → E} {x w z : E}
    (hH : 0 < H) (hK : 0 < K) (hb : 0 < b) (hs : K*b ≤ 1)
    (h : nhPoint u v t N a H K b x) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    let g := fun y => t y • N y
    let P := fun y => D v (y+g y)
    let k := fun y => (a y - P y (N y))⁻¹
    let I := 4*(H+(H+2*H))
    let f := fun y => k y * (P y - D u y) w
    let A := fun y => k y * t y
    ContDiffAt ℝ 1 f x ∧ |f x| ≤ 2*(H*K+K)*b ∧
    ContDiffAt ℝ 1 A x ∧ |A x| ≤ 2*K*b ∧ ‖D A x‖ ≤ (2*K+K*I)*b ∧
    ContDiffAt ℝ 1 P x ∧ ‖P x‖ ≤ 1 ∧ ‖D P x‖ ≤ 2*H ∧
    ‖D N x w‖ ≤ H ∧ |D a x w| ≤ H ∧
    ‖D f x z‖ ≤ 2*(‖D (D v) (x+g x) - D (D v) x‖ + |D (D (v-u)) x z w|) +
      (2*H*K+(H*K+K)*I)*b ∧
    D t x w = f x + A x * (P x (D N x w) - D a x w) := by
  intro g P k I f A
  obtain ⟨hu,hv,hv',ht,hn,ha,hn',hdn,hda,h₂,hp,hd,hmin,hg,hb',hdt,he⟩ := h
  obtain ⟨h₁,hf,h₃,h₄,h₅,h₆,h₇,h₈⟩ :=
    nh_factors hH hK hb hu hv hv' (ht.smul hn) ht hn ha hn' hdn hda h₂ hp hd hmin
      hg hs hb' hdt hw hz
  refine ⟨h₁,hf,h₃,h₄,h₅,h₆,hp,h₇,?_,?_,h₈,?_⟩
  · simpa only [hw,mul_one] using (D N x).le_of_opNorm_le hdn w
  · simpa only [hw,mul_one,Real.norm_eq_abs] using (D a x).le_of_opNorm_le hda w
  have hdiff := ((hv.differentiableAt (by decide)).hasFDerivAt.sub
    (hu.differentiableAt (by decide)).hasFDerivAt).fderiv
  rw [nh_derivative hu hv' hv ht hn ha he hmin, hdiff]
  simp only [f, A, k, P, g, smul_apply, smul_eq_mul, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply]
  ring

end RemovableSingularityLean.LocalGeometry
