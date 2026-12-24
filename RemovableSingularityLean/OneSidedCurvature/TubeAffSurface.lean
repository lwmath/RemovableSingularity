/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffPatch
public import RemovableSingularityLean.OneSidedCurvature.TubeAffTestContinuous
import RemovableSingularityLean.OneSidedCurvature.TubeAffGlue
import RemovableSingularityLean.LocalGeometry.SVCover
import Mathlib.Tactic.NormNum

/-!
# Weak affine equation on a surface window

§4. A single projected component on
the oriented window has an explicit common flux and source. Test by
any Lipschitz function of compact relative support. The chart radius,
the frame and the orientation of other windows do not affect the bound.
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

theorem tube_aff_surface_uniform {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
    (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
    (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
    (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
    tubeChordBounds F J₀ → ∀ {S U W : Set E3} {e t : E3} {w : E3 → ℝ}
      {N : E3 → E3} {f : E3 → Fin 2 → E3},
      let h := graphHeight e w
      let a := svShape (S ∩ W) N
      let J := tubeAffTest F e t w (S ∩ W) N f
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 → ‖t‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      IsOpen W → W ⊆ U → ContinuousOn N (S ∩ W) →
      (∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S ∩ W, ‖N y‖ = 1 ∧
        (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
        Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
        joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0) →
      MeasurableSet (S ∩ W) → (∀ y ∈ S ∩ W, y + (-h y) • e ∈ U) →
      (∀ y ∈ S ∩ W,
        let R := tubeAffFields F e t w y (N y) (a y)
        ‖R.1‖ ≤ C * (tubeTilt S e w y + |h y|) ∧
        |R.2| ≤ C * (tubeDefect S (leafNormal h) (tubeReference e w) y +
          tubeTilt S e w y + |h y|)) ∧
      ∀ u : E3 → ℝ, HasCompactSupport ((S ∩ W).domRestrict u) →
        (∃ K, LipschitzOnWith K u (S ∩ W)) →
        IntegrableOn (fun y => J y (svJet (S ∩ W) N u y)) (S ∩ W) μ ∧
          (∫ y in S ∩ W, J y (svJet (S ∩ W) N u y) ∂μ) = 0 := by
  obtain ⟨C,hC,hfamily⟩ := tube_aff_patch hl hL hJ₀
  refine ⟨C,hC,?_⟩
  intro F hb hh hf hjet
    S U W e t w N f h a J ho hu he ht hw hd hm href hs hstat hW hWU hN hn hdata hmeas hfoot
  have H (y) (hy : y ∈ S ∩ W) := hfamily hb hh hf hjet (f := f) ho hu he ht hw hd hm href hs hstat hW hWU hN hn
    (fun z hz => ⟨(hdata z hz).2.2.2.1,(hdata z hz).2.2.2.2.1⟩) y hy (hfoot y hy)
  refine ⟨fun y hy => ⟨(H y hy).1,(H y hy).2.1⟩,?_⟩
  have hc : ContinuousOn J (S ∩ W) := tube_aff_test_continuous hf he ht hw hd hm
    (hu.trans (closedBall_subset_ball (by norm_num))) (inter_subset_right.trans hWU)
    hfoot hN (sv_cover hs hW hN hn) hdata
  intro u hk hLip
  refine tube_aff_glue hmeas J ?_ hk hLip
  intro y hy
  obtain ⟨p,hp,heq⟩ := (H y hy).2.2
  exact ⟨p,hp,hc.comp (fun z hz => (p.hc z (ball_subset_closedBall hz)).continuousAt.continuousWithinAt)
    (fun z hz => (sv_patch_mem p hz).1),heq⟩

theorem tube_aff_surface {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S U W : Set E3} {e t : E3} {w : E3 → ℝ}
      {N : E3 → E3} {f : E3 → Fin 2 → E3},
      let h := graphHeight e w
      let a := svShape (S ∩ W) N
      let J := tubeAffTest F e t w (S ∩ W) N f
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 → ‖t‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      IsOpen W → W ⊆ U → ContinuousOn N (S ∩ W) →
      (∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S ∩ W, ‖N y‖ = 1 ∧
        (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
        Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
        joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0) →
      MeasurableSet (S ∩ W) → (∀ y ∈ S ∩ W, y + (-h y) • e ∈ U) →
      (∀ y ∈ S ∩ W,
        let R := tubeAffFields F e t w y (N y) (a y)
        ‖R.1‖ ≤ C * (tubeTilt S e w y + |h y|) ∧
        |R.2| ≤ C * (tubeDefect S (leafNormal h) (tubeReference e w) y +
          tubeTilt S e w y + |h y|)) ∧
      ∀ u : E3 → ℝ, HasCompactSupport ((S ∩ W).domRestrict u) →
        (∃ K, LipschitzOnWith K u (S ∩ W)) →
        IntegrableOn (fun y => J y (svJet (S ∩ W) N u y)) (S ∩ W) μ ∧
          (∫ y in S ∩ W, J y (svJet (S ∩ W) N u y) ∂μ) = 0 := by
  obtain ⟨J₀,hJ₀,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := tube_aff_surface_uniform hl hL hJ₀
  exact ⟨C,hC,h hb hh hf hjet⟩

end RemovableSingularityLean.OneSidedCurvature
