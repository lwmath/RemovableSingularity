/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeIsoAligned
import RemovableSingularityLean.OneSidedCurvature.TubeIsoSign
import Mathlib.Tactic.NormNum

/-!
# The two isotropy bounds for the logarithmic test

§4. These estimates are independent of the defining
equation. Z is the principal trace and X is the energy of the
contraction with the tilt in the reference metric. The error remains
valid when the actual tilt is zero.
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

theorem tube_iso {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ} {u : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w x
      let N := leafNormal h
      let d := tubeDefect S N (tubeReference e w) x
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      x ∈ S → x ∈ U → x + (-h x) • e ∈ U → f + |h x| ≤ u →
      ∀ g, defines_surface_at 2 g S x →
        let v := fun y => svProj (N y) (leafNormal g y)
        let P := joP F (x,leafNormal g x)
        let A := tubeMetric F x (N x)
        let G := (svProj (leafNormal g x)).comp (ContinuousLinearMap.adjoint (D v x))
        let Z := ∑ i, P (G (A (b₃ i))) (G (b₃ i))
        let X := P (G (A (v x))) (G (A (v x)))
        let δ := C * u * (1 + (d + u)) * (d + u)
        l ^ 2 / 8 * d ^ 2 - δ ≤ Z ∧ 2 * X ≤ Z * ⟪A (v x),v x⟫ + δ * f ^ 2 := by
  obtain ⟨C,hC,h⟩ := tube_iso_aligned hl hL hJ₀
  refine ⟨C,hC,?_⟩
  intro F hb hh hf hell hchord
    S U e x w u h₀ f N d ho hu he hw hd hm href hs hstat hx hxU hyU hfu k hk
  obtain ⟨g,hg,hest⟩ := h hb hh hf hell hchord ho hu he hw hd hm href hs hstat hx hxU hyU hfu
  have hxB : x ∈ B := closedBall_subset_ball (by norm_num) (hu hxU)
  obtain ⟨hp,hsign⟩ := tube_iso_sign hs hx hg hk (hh x hxB) he
    (w := w) ((ho.eventually_mem hxU).mono hw)
  dsimp only at hsign hest ⊢
  rcases hsign with ⟨hv,hG⟩|⟨hv,hG⟩
  · rw [hp,hG,hv] at hest
    exact hest
  rw [hp,hG,hv] at hest
  simpa only [neg_apply,map_neg,neg_neg,inner_neg_left,inner_neg_right] using hest

end RemovableSingularityLean.OneSidedCurvature
