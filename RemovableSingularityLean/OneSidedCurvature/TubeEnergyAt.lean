/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeEnergyBound
public import RemovableSingularityLean.OneSidedCurvature.TubeEnergyData
public import RemovableSingularityLean.OneSidedCurvature.HigherWindowStability
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.OneSidedCurvature.HigherLipJet

/-!
# Comparing the affine equation with the stability density

§4. Insert the actual surface jets wherever the two
Lipschitz product rules hold. The result retains the same potential
and frame in the stability term and all three weak equations.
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

theorem tube_energy_at {C L c l K : ℝ} (hC : 0 < C) (hL : 0 ≤ L)
    (hc : 0 < c) (hl : 0 < l) (hK : 0 ≤ K)
    {e y : E3} {w ζ : E3 → ℝ} (E : E3 → Fin 2 → E3)
    (hs : embedded_surface S) (ho : IsOpen W) (hy : y ∈ S ∩ W)
    (hn : euclideanUnitNormal S y (N y))
    (hreg : ContDiffAt ℝ 3 (Function.uncurry F) (y,N y)) :
    let M := S ∩ W
    let h := graphHeight e w
    let f := tubeTilt S e w
    let d := tubeDefect S (leafNormal h) (tubeReference e w)
    let P := joP F (y,N y)
    let a := (svJet M N f y).2
    let v := fun i => tubeComponent e (b₃ i) w N
    let X := fun i => (svJet M N (v i) y).2
    let R := fun i => tubeAffFields F e (b₃ i) w y (N y) (svShape M N y)
    let G := (svJet M N ζ y).2
    let J := fun i => tubeAffTest F e (b₃ i) w M N E y (svJet M N (ζ ^ 2 * v i) y)
    let Q := svQuadratic F M N E (y,svJet M N (ζ * f) y)
    let B₀ := K + l + 2 * (18 * C ^ 2 / c + 3 * C * (6 * L + 2))
    (0 ≤ f y ∧ 0 ≤ d y ∧ (∑ i, v i y ^ 2) = f y ^ 2 ∧
      (∑ i, v i y • X i) = f y • a ∧ (∀ i, |v i y| ≤ f y) ∧
      (∀ i, ‖X i‖ ≤ d y + 6 * L * f y) ∧
      c * d y ^ 2 - l * (f y ^ 2 + h y ^ 2) ≤ (∑ i, P (X i) (X i)) - P a a) →
    (∀ i, ‖(R i).1‖ ≤ C * (f y + |h y|) ∧ |(R i).2| ≤ C * (d y + f y + |h y|)) →
    (svJet M N (ζ * f) y).2 = ζ y • a + f y • G →
    (∀ i, (svJet M N (ζ ^ 2 * v i) y).2 =
      ζ y ^ 2 • X i + (2 * ζ y * v i y) • G) →
    P G G ≤ K * ‖G‖ ^ 2 →
    Q - (∑ i, J i) ≤ B₀ * ((ζ y ^ 2 + ‖gapBaseGradient S ζ y‖ ^ 2) * (f y ^ 2 + h y ^ 2))
      - c / 2 * (ζ y ^ 2 * d y ^ 2) := by
  intro M h f d P a v X R G J Q B₀ H herr hprod hsquare hp
  obtain ⟨hf,hd,hv,hx,hcomp,hgrad,hang⟩ := H
  let q := joQ F (y,N y) (E y) (fun i => svShape M N y (E y i))
  let T := fun i => ζ y ^ 2 • X i + (2 * ζ y * v i y) • G
  have he (i) : J i = P (X i) (T i) - q * v i y * (ζ y ^ 2 * v i y) -
      (R i).1 (T i) + (R i).2 * (ζ y ^ 2 * v i y) := by
    unfold J
    rw [tube_aff_test_apply]
    rw [hsquare i]
    rfl
  have heq : Q = P (ζ y • a + f y • G) (ζ y • a + f y • G) - q * (ζ y * f y) ^ 2 := by
    unfold Q svQuadratic
    dsimp only
    rw [hprod]
    rfl
  have hζ : gapBaseGradient S ζ y = G := congrArg Prod.snd (higher_lip_jet hs ho hy hn ζ)
  rw [hζ,heq,← mul_assoc B₀]
  simp only [he]
  exact tube_energy_bound hC hL hc hl hK (joP_symmetric hreg) (v := fun i => v i y)
    (R := fun i => (R i).1) (g := fun i => (R i).2) hf hd hv hx hcomp hgrad herr hang q (ζ y) G hp

end RemovableSingularityLean.OneSidedCurvature
