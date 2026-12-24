/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeTiltLip
public import RemovableSingularityLean.OneSidedCurvature.TubeAngle
public import RemovableSingularityLean.OneSidedCurvature.TubeTiltCross
public import RemovableSingularityLean.OneSidedCurvature.TubeTiltDerivative
import RemovableSingularityLean.OneSidedCurvature.HigherLipJet
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Projected component data in an oriented window

§4. A defining equation need only
represent the normal along the surface. Its projected components
then have exactly the tangential derivatives used by stability.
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

theorem tube_energy_data {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U W : Set E3} {e : E3} {w : E3 → ℝ} {N : E3 → E3},
      let h := graphHeight e w
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      IsOpen W → W ⊆ U → ContinuousOn N (S ∩ W) →
      (∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      ∀ y ∈ S ∩ W, y + (-h y) • e ∈ U →
      let P := joP F (y,N y)
      let f := tubeTilt S e w y
      let d := tubeDefect S (leafNormal h) (tubeReference e w) y
      let a := (svJet (S ∩ W) N (tubeTilt S e w) y).2
      let v := fun i => tubeComponent e (b₃ i) w N y
      let X := fun i => (svJet (S ∩ W) N (tubeComponent e (b₃ i) w N) y).2
      0 ≤ f ∧ 0 ≤ d ∧ (∑ i, v i ^ 2) = f ^ 2 ∧ (∑ i, v i • X i) = f • a ∧
        (∀ i, |v i| ≤ f) ∧ (∀ i, ‖X i‖ ≤ d + 6 * L * f) ∧
        c * d ^ 2 - l * (f ^ 2 + h y ^ 2) ≤ (∑ i, P (X i) (X i)) - P a a := by
  obtain ⟨c,hc,hangle⟩ := tube_angle hl hL hJ₀
  refine ⟨c,hc,?_⟩
  intro F hb hh hf hell hjet
    S U W e w N h ho hu he hw hd hm href hs hstat hW hWU hN hn y hy hfoot P f d a v X
  obtain ⟨k,hk,hkn⟩ := tube_tilt_orient hs hW hN hn y hy
  let V := fun i => tubeComponent e (b₃ i) w (leafNormal k)
  have hn' := hkn.self_of_nhdsWithin hy.1
  have heq (i) : tubeComponent e (b₃ i) w N =ᶠ[𝓝[S] y] V i :=
    hkn.mono fun z hz => congrArg (fun n => ⟪b₃ i,svProj (leafNormal h z) n⟫) hz
  have hv : v = fun i => V i y := funext fun i => (heq i).self_of_nhdsWithin hy.1
  have hj (u) : (svJet (S ∩ W) N u y).2 = gapBaseGradient S u y :=
    congrArg Prod.snd (higher_lip_jet hs hW hy (hn y hy) u).symm
  have hx : X = fun i => gapBaseGradient S (V i) y := by
    funext i
    unfold X
    rw [hj]
    simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,
      (heq i).fderivWithin_eq_of_mem hy.1]
  have ha : a = gapBaseGradient S (tubeTilt S e w) y := hj _
  have hp : P = joP F (y,leafNormal k y) := by unfold P; rw [hn']
  obtain ⟨hsq,hcross,hcomp⟩ := tube_tilt_cross hs hy.1 hk he
    ((ho.eventually_mem (hWU hy.2)).mono hw)
  rw [hv,hx,ha,hp]
  refine ⟨div_nonneg (norm_nonneg _) (norm_nonneg _),?_,hsq,hcross,hcomp,?_,?_⟩
  · simp only [d,tubeDefect,tubeChoice,tubeDistance]
    split_ifs <;> positivity
  · exact fun i => tube_tilt_derivative hs hy.1 hk ho he hw hd hm (hWU hy.2) ((b₃).orthonormal.1 i)
  exact hangle hb hh hf hell hjet ho hu he hw hd hm href hs hstat hy.1 (hWU hy.2) hfoot k hk

end RemovableSingularityLean.OneSidedCurvature
