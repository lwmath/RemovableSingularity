/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAngularEnergy
import RemovableSingularityLean.OneSidedCurvature.TubeMinimum
import RemovableSingularityLean.OneSidedCurvature.TubeAngularGradient
import RemovableSingularityLean.OneSidedCurvature.TubeEnergySign
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import Mathlib.Tactic.Positivity

/-!
# Angular energy estimate for the actual tilt

§4. The estimate holds in any defining equation. At
zero tilt the intrinsic gradient vanishes by the minimum principle
for the within derivative, and either tangent row suffices.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry FiniteGenus RemovalCriteria Metric
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ

local notation "𝔹" => ball (0 : E3) 1

theorem tube_angle {M l : ℝ} (hl : 0 < l) (hM : 0 ≤ M)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ 𝔹, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ 𝔹, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ 𝔹, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ 𝔹, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n,v⟫ = 0 →
        l * ‖v‖ ^ 2 ≤ joP F (y,n) v v) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w x
      let N := leafNormal h
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ M) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      x ∈ S → x ∈ U → x + (-h x) • e ∈ U →
      ∀ k, defines_surface_at 2 k S x →
        let P := joP F (x,leafNormal k x)
        let v := fun y => svProj (N y) (leafNormal k y)
        let X := fun i => gapBaseGradient S (fun y => ⟪b₃ i,v y⟫) x
        let a := gapBaseGradient S (tubeTilt S e w) x
        C * tubeDefect S N (tubeReference e w) x ^ 2 - l * (f ^ 2 + h x ^ 2) ≤
          (∑ i, P (X i) (X i)) - P a a := by
  obtain ⟨K,hK,hest⟩ := tube_angular_bound hl hM hJ₀
  refine ⟨l / (3 * K ^ 2),by positivity,?_⟩
  intro F hb hh hf hell hjet
    S U e x w h f N ho hu he hw hd hm href hs hstat hx hxU hyU k hk
  let a := gapBaseGradient S (tubeTilt S e w) x
  let E := fun g : E3 → ℝ =>
    let P := joP F (x,leafNormal g x)
    let v := fun y => svProj (N y) (leafNormal g y)
    let X := fun i => gapBaseGradient S (fun y => ⟪b₃ i,v y⟫) x
    (∑ i, P (X i) (X i)) - P a a
  obtain ⟨g,hg,hn,hrow⟩ := hest hb hh hf hell hjet ho hu he hw hd hm href hs hstat hx hxU hyU
  have hxB : x ∈ 𝔹 := closedBall_subset_ball (by norm_num) (hu hxU)
  have heq : E g = E k := tube_energy_sign hx hg hk (hh x hxB) N a
  refine le_trans ?_ heq.le
  let n := leafNormal g x
  let v := fun y => svProj (N y) (leafNormal g y)
  let L := (svProj n).comp (ContinuousLinearMap.adjoint (D v x))
  let P := joP F (x,n)
  have hN : ‖N x‖ = 1 :=
    (graph_height_reference_normal he
      ((tube_height_jet he hw hd hm hxU).1.differentiableAt (by decide))).2.2.2.1
  have htan (t) : ⟪n,L t⟫ = 0 := tube_proj_tangent hn _
  have hpos : 0 ≤ tubeDefect S N (tubeReference e w) x := by
    simp only [tubeDefect,tubeChoice,tubeDistance]
    split_ifs <;> positivity
  obtain ⟨hr,_,hgrad,hcomp⟩ := tube_angular_gradient hs hx hg he
    ((ho.eventually_mem hxU).mono (fun y hy => hw y hy))
  have hr' : f = ‖v x‖ := hr.eq_of_nhdsWithin hx
  have hE : E g = (∑ i, P (L (b₃ i)) (L (b₃ i))) - P a a := by
    have hX (i) : gapBaseGradient S (fun y => ⟪b₃ i,v y⟫) x = L (b₃ i) := hcomp _
    change (∑ i, P (gapBaseGradient S (fun y => ⟪b₃ i,v y⟫) x)
      (gapBaseGradient S (fun y => ⟪b₃ i,v y⟫) x)) - P a a = _
    simp only [hX]
  rw [hE]
  by_cases hv : v x = 0
  · have hzero : f = 0 := hr'.trans (norm_eq_zero.mpr hv)
    have hmin : IsLocalMinOn (tubeTilt S e w) S x := by
      filter_upwards with y
      exact hzero.trans_le (div_nonneg (norm_nonneg _) (norm_nonneg _))
    have ha : a = 0 := tube_minimum hs hx hmin
    rw [ha,map_zero,sub_zero]
    exact tube_angular_zero hl hK hN hpos hv htan (hell x hxB n hn) hrow
  have hfx : 0 < f := hr'.symm ▸ norm_pos_iff.mpr hv
  have ha : a = L (‖v x‖⁻¹ • v x) := hgrad hfx
  rw [ha]
  exact tube_angular_energy hl hK hN hpos hv htan (hell x hxB n hn) hrow

end RemovableSingularityLean.OneSidedCurvature
