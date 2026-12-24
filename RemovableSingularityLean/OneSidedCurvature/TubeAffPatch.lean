/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module
public import RemovableSingularityLean.OneSidedCurvature.TubeAffTest
public import RemovableSingularityLean.OneSidedCurvature.TubeAffPatchJet
import RemovableSingularityLean.OneSidedCurvature.TubeAffParam
import RemovableSingularityLean.OneSidedCurvature.TubeAffCover
import Mathlib.Tactic.NormNum

/-!
# Realizing the affine equation around every point

§4. Start at the vertical foot and shrink the target
chart so that it projects into the reference disk. The signed local
defining equation represents the chosen normal on this window.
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

theorem tube_aff_patch {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
    (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
    (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
    (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
    tubeChordBounds F J₀ → ∀ {S U W : Set E3} {e t : E3} {w : E3 → ℝ}
      {N : E3 → E3} {f : E3 → Fin 2 → E3},
      let h := graphHeight e w
      let J := tubeAffTest F e t w (S ∩ W) N f
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 → ‖t‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      IsOpen W → W ⊆ U → ContinuousOn N (S ∩ W) →
      (∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S ∩ W, Orthonormal ℝ (f y) ∧ ∀ i, ⟪N y,f y i⟫ = 0) →
      ∀ y ∈ S ∩ W, y + (-h y) • e ∈ U →
      let R := tubeAffFields F e t w y (N y) (svShape (S ∩ W) N y)
      ‖R.1‖ ≤ C * (tubeTilt S e w y + |h y|) ∧
      |R.2| ≤ C * (tubeDefect S (leafNormal h) (tubeReference e w) y +
        tubeTilt S e w y + |h y|) ∧
      ∃ p : SVPatch (S ∩ W) N, y ∈ p.O ∧
        ∀ v : Plane → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ Disk p.r →
          (∫ x in Disk p.r, joArea p.X x * J (p.X x) (v x,svGrad p.X v x)) = 0 := by
  obtain ⟨C,hC,hfamily⟩ := tube_aff hl hL hJ₀
  refine ⟨C,hC,?_⟩
  intro F hb hh hf hjet
    S U W e t w N f h J ho hu he ht hw hd hm href hs hstat hW hWU hN hn hfr y hy hy' R
  obtain ⟨r,a,X₀,P,hr,ha,hc₀,hi₀,hmap₀,hz,hcoord₀,hP,hPy,hcoord⟩ :=
    tube_aff_param he ho hw hy'
  obtain ⟨p,d,hyp,hmap,hS,hdef⟩ :=
    tube_aff_cover hs hW hN hn hy hP.continuous.continuousAt hPy (half_pos hr)
  have hU (x) (hx : x ∈ Cl p.r) := hWU (p.hmem x hx).2
  have H := hfamily hb hh hf hjet (f := f ∘ p.X) (P := P ∘ p.X) (d := d) ho hu he ht hw hd hm href hs hstat
    (half_pos hr) (half_lt_self hr) ha hc₀ hi₀ hmap₀ (fun _ _ => Eventually.of_forall hz)
    (fun z _ => hcoord₀ z) (fun x hx => hP.contDiffAt.comp x (p.hc x hx)) hmap p.hc p.hi
    (fun {x} hx => hU x hx) hS (fun x hx => (hdef x hx).1) (fun x _ => hcoord (p.X x))
    (fun x hx => by
      have h' := ball_subset_closedBall hx
      change Orthonormal ℝ (f (p.X x)) ∧ ∀ i, ⟪leafNormal d (p.X x),f (p.X x) i⟫ = 0
      rw [(hdef x h').2]
      exact hfr _ (p.hmem x h'))
  have hbound : ‖R.1‖ ≤ C * (tubeTilt S e w y + |h y|) ∧
      |R.2| ≤ C * (tubeDefect S (leafNormal h) (tubeReference e w) y +
        tubeTilt S e w y + |h y|) := by
    obtain ⟨z,hz',hyz⟩ := show y ∈ p.X '' Disk p.r from p.hiso ▸ ⟨hy,hyp⟩
    unfold R
    rw [← hyz,tube_aff_surface_shape p hz' hdef,← (hdef z (ball_subset_closedBall hz')).2]
    exact H.1 z hz'
  refine ⟨hbound.1,hbound.2,p,hyp,?_⟩
  intro v hv hk hts
  have hc := (tube_aff_patch_jet p t he (fun z h' => hw z (hWU h'.2))).1
  refine Eq.trans (setIntegral_congr_fun measurableSet_ball ?_) (H.2 v hv hk hts).2
  intro x hx
  exact congrArg (joArea p.X x * ·)
    (tube_aff_test_chart (e := e) (t := t) (w := w) p hx hdef (hc x hx) F f (v x,svGrad p.X v x))

end RemovableSingularityLean.OneSidedCurvature
