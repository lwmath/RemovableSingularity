/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPatchCore
public import RemovableSingularityLean.IntrinsicFlux.FluxAnglePair
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Polar inverse charts on all selected terminal rays

§5. Choose the scale before the stationary
surface. The inverse coordinate used to compute the Jacobian is
independent of the test function and of the choice of interface arc.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

local notation "B" => Metric.ball (0 : E3) 1

theorem flux_angle_fans {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r : ℝ, 0 < r ∧
      ∀ {S U P Z : Set E3} {d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ},
      embedded_surface S → proper_in S U → IsOpen U → FluxPatchStationary F S →
      P ⊆ S → Z ⊆ P → (∀ p ∈ Z, ‖p‖ < 1 / 4) → 0 < d → d ≤ r → 0 < k →
      (∀ p ∈ Z, ∃ (a b : E3) (δ : ℝ), 0 < δ ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 ∧
        MassFlowOn S (A p) (Ioo (-δ) (2*d)) ∧ (∀ θ, A p (0,θ) = (p,rayDirection a b θ)) ∧
        InjOn (rayDirection a b) (Ioc (-π) π)) →
      let s := fluxRadius S P d k
      (∀ p ∈ Z, let l := k * R S d p / 20
        ∀ θ ∈ Ioc (-π) π, T p θ ∈ Ico (2*l) (2*d) ∧ s (A p (T p θ,θ)).1 = l + T p θ) →
      ∃ G : E3 × ℝ → E3 → Q, ∀ q ∈ Z ×ˢ Ioc (-π) π,
        FluxAngleChart S s (A q.1) (T q.1 q.2,q.2) (G q) := by
  obtain ⟨r,hr,_,hreg⟩ := flux_regular_fans hl hb hh hf hell
  refine ⟨r,hr,?_⟩
  intro S U P Z d k A T hs hp ho hstat hPS hZ hpos hd hd' hk hfan s hstop
  suffices hh : ∀ q ∈ Z ×ˢ Ioc (-π) π, ∃ G : E3 → Q,
      FluxAngleChart S s (A q.1) (T q.1 q.2,q.2) G by
    choose! G hG using hh
    exact ⟨G,hG⟩
  rintro ⟨p,θ⟩ ⟨h,hθ⟩
  obtain ⟨a,b,δ,hδ,ha,hb,hab,hA,h0,_⟩ := hfan p h
  obtain ⟨ht,he⟩ := hstop p h θ hθ
  have hl := mul_pos hk (cappedRadius_pos hs hd (hPS (hZ h)))
  have ht' : T p θ ∈ Ioo 0 (2*d) :=
    ⟨(by positivity : 0 < 2*(k * R S d p / 20)).trans_le ht.1,ht.2⟩
  obtain ⟨G,hg,hG,hi,_,hj⟩ := hreg hs hp ho hstat (hpos p h) hδ hd hd' hA h0 ha hb hab
    (T p θ,θ) ht'
  refine ⟨G,hg,hG,hi,hj.mono (fun _ h => h.2.1),?_⟩
  exact flux_angle_chart (q := (T p θ,θ)) hs hp ho hPS (hZ h) hd hk hδ ha hb hab hA h0 ht' hg hG
    (hj.mono fun _ h => ⟨h.1,h.2.1⟩) he

end RemovableSingularityLean.IntrinsicFlux
