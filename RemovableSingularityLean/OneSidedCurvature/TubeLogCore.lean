/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogRadial
public import RemovableSingularityLean.OneSidedCurvature.TubeLogIso
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Principal logarithmic inequality with an arbitrary gradient loss

§4. Restore the full radial contraction with an arbitrarily
small loss on the logarithmic gradient. This leaves a strictly positive
coefficient for absorbing the lower-order flux errors.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_log_core {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ} {η τ : ℝ},
      let h := graphHeight e w
      let N := leafNormal h
      let d := tubeDefect S N (tubeReference e w) x
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      S ⊆ U → x ∈ S → x + (-h x) • e ∈ U → η ∈ Ioo (0 : ℝ) 1 →
      0 ≤ h x → 0 < τ → h x + τ ≤ 1 →
      ∀ g, defines_surface_at 2 g S x →
        let v := fun y => svProj (N y) (leafNormal g y)
        let P := joP F (x,leafNormal g x)
        let A := tubeMetric F x (N x)
        let G := (svProj (leafNormal g x)).comp (ContinuousLinearMap.adjoint (D v x))
        let Z := ∑ i, P (G (A (b₃ i))) (G (b₃ i))
        let X := P (G (A (v x))) (G (A (v x)))
        let s := tubeLogSquare F e w (leafNormal g) τ
        let a := (2 * s x)⁻¹ • gapBaseGradient S s x
        c * η ^ 2 * d ^ 2 / s x - ξ * η ^ 2 * ‖a‖ ^ 2 - C * (1 + d ^ 2) ≤
          η * (Z / s x - 2 * X / s x ^ 2) := by
  obtain ⟨K,hK,hmtr⟩ := tube_metric hJ₀
  obtain ⟨J,hJ,hlocal⟩ := tube_log_local_uniform hl hL hJ₀
  obtain ⟨α,R,hα,hR,hrad⟩ := tube_log_radial hl hK hJ hξ
  obtain ⟨C,hC,hiso⟩ := tube_log_iso hl hL hJ₀ hα
  have ha := hα.1
  refine ⟨α * (l ^ 2 / 8) / 2,C + R,by positivity,by positivity,?_⟩
  intro F hb hh hf hell hchord
    S U e x w η τ h N d ho hu he hw hd hm href hs hstat hsu hx hyU hη h₀ hτ hH
    g hg v P A G Z X s a
  have hxU := hsu hx
  obtain ⟨hp,hlo,_,_,_,_,herr,_⟩ :=
    hlocal hh hf hell hchord ho hu he hw hd hm hs hsu hx hg (add_pos_of_nonneg_of_pos h₀ hτ)
  have hn : ‖leafNormal g x‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  obtain ⟨_,_,hP,_,_⟩ := hmtr hh hf hchord (hu hxU) hn hn (by rw [real_inner_self_eq_norm_sq]; positivity)
  have hx' : X ≤ K * ‖G (A (v x))‖ ^ 2 := by
    change joP F (x,leafNormal g x) _ _ ≤ _
    rw [← tube_metric_inner,sq,← mul_assoc]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_of_opNorm_le _ hP _) (norm_nonneg _))
  have hr : 2 * α * η ^ 2 * X / s x ^ 2 ≤ ξ * η ^ 2 * ‖a‖ ^ 2 + R :=
    hrad hη hp hlo hx' herr
  obtain ⟨_,hi⟩ := hiso hb hh hf hell hchord ho hu he hw hd hm href hs hstat hx hxU hyU hη h₀ hτ hH g hg
  change α * (l ^ 2 / 8) / 2 * η ^ 2 * d ^ 2 / s x - C * (1 + d ^ 2) ≤
    η * (Z / s x - (2 - 2 * (α * η)) * X / s x ^ 2) at hi
  simp only [div_eq_mul_inv] at hi hr ⊢
  linarith only [hi,hr,mul_nonneg hR.le (sq_nonneg d)]

end RemovableSingularityLean.OneSidedCurvature
