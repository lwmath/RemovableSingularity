/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeIso
import RemovableSingularityLean.OneSidedCurvature.TubeLogPrincipal
import RemovableSingularityLean.OneSidedCurvature.TubeAngularGradient
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Principal part of the logarithmic test on the surface

§4. Use the actual graph height, the reference metric
at the surface point and any oriented local equation. This is the
principal part, before the weak product rule and flux errors.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_log_iso {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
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
      x ∈ S → x ∈ U → x + (-h x) • e ∈ U → η ∈ Ioo (0 : ℝ) 1 →
      0 ≤ h x → 0 < τ → h x + τ ≤ 1 →
      ∀ g, defines_surface_at 2 g S x →
        let v := fun y => svProj (N y) (leafNormal g y)
        let P := joP F (x,leafNormal g x)
        let A := tubeMetric F x (N x)
        let G := (svProj (leafNormal g x)).comp (ContinuousLinearMap.adjoint (D v x))
        let Z := ∑ i, P (G (A (b₃ i))) (G (b₃ i))
        let X := P (G (A (v x))) (G (A (v x)))
        let s := ⟪A (v x),v x⟫ + (h x + τ) ^ 2
        0 < s ∧ α * (l ^ 2 / 8) / 2 * η ^ 2 * d ^ 2 / s - C * (1 + d ^ 2) ≤
          η * (Z / s - (2 - 2 * (α * η)) * X / s ^ 2) := by
  obtain ⟨J,hJ,hiso⟩ := tube_iso hl hL hJ₀
  obtain ⟨C,hC,hlog⟩ := tube_log_principal hl (by positivity : 0 < l ^ 2 / 8) hJ hα
  refine ⟨C,hC,?_⟩
  intro F hb hh hf hell hchord
    S U e x w η τ h N d ho hu he hw hd hm href hs hstat hx hxU hyU hη h₀ hτ hH
    g hg v P A G Z X s
  let f := tubeTilt S e w x
  have hxB : x ∈ B := closedBall_subset_ball (by norm_num) (hu hxU)
  obtain ⟨_,hr,_,_⟩ := tube_height_jet he hw hd hm hxU
  have hN : ‖N x‖ = 1 := NormedSpace.norm_normalize
    (norm_pos_iff.mp (zero_lt_one.trans_le hr.1))
  have heq : f = ‖v x‖ := (tube_angular_gradient hs hx hg he
    ((ho.eventually_mem hxU).mono hw)).1.self_of_nhdsWithin hx
  have hfx : f ∈ Icc (0 : ℝ) 1 := by
    rw [heq]
    exact ⟨norm_nonneg _,(tube_proj_le hN _).trans_eq
      (gap_local_normal_eventually hg).self_of_nhds.2.1⟩
  have hq : l * f ^ 2 ≤ ⟪A (v x),v x⟫ := by
    unfold A
    rw [tube_metric_inner,heq]
    exact hell x hxB (N x) hN _ (tube_proj_tangent hN _)
  have hq₀ := (by positivity : 0 ≤ l * f ^ 2).trans hq
  have hp := add_pos_of_nonneg_of_pos h₀ hτ
  have hu' : f + |h x| ≤ f + (h x + τ) := by rw [abs_of_nonneg h₀]; linarith
  obtain ⟨hz,hx'⟩ := hiso hb hh hf hell hchord ho hu he hw hd hm href hs hstat hx hxU hyU hu' g hg
  have hdp : 0 ≤ d := by
    simp only [d,tubeDefect,tubeChoice,tubeDistance]
    split_ifs <;> positivity
  exact ⟨add_pos_of_nonneg_of_pos hq₀ (pow_pos hp _),hlog hη hfx ⟨hp,hH⟩ hq hdp hz hx'⟩

end RemovableSingularityLean.OneSidedCurvature
