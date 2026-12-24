/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVHorizontalTest
public import RemovableSingularityLean.LocalGeometry.AVGradient
import RemovableSingularityLean.LocalGeometry.AVFlow
import RemovableSingularityLean.LocalGeometry.AVJet

/-!
# Covariant derivative of the area vector of an actual flow

§2. One local chart works for every initial normal and
every test vector. The derivative is tested by scalar pairings with
arbitrary fields parallel to first order at the initial point.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Filter Set Topology RemovalCriteria
open scoped Bundle ContDiff Manifold RealInnerProductSpace

local notation "End₃" => E3 →L[ℝ] E3

local notation "I₃" => 𝓘(ℝ, E3)
local notation "T" => TangentSpace I₃

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => T x)] {e : OpenPartialHomeomorph N E3}
  {p : ℝ → E3} {c : ℝ → N} {u y : E3}

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]
  {X : (x : N) → T x} {ε : ℝ} {Φ : ℝ → N → N}

/-- The flow differential transports each area vector with covariant
rate `(div X) n − (∇X)* n` in the initial tangent space. The tested
derivatives hold for all first-order parallel tests through every vector. -/
theorem av_flow_area_rate
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hε : 0 < ε) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε)) (x : N) :
    ∃ (e : OpenPartialHomeomorph N E3) (p : ℝ → E3) (u : E3),
      e ∈ IsManifold.maximalAtlas I₃ ∞ N ∧ x ∈ e.source ∧ p 0 = e x ∧
      HasDerivAt p u 0 ∧
      (∀ᶠ t in 𝓝 0, Φ t x ∈ e.source ∧ p t = e (Φ t x)) ∧
      (∀ w : T x, ∃ W, avParallel e (fun t => Φ t x) p u w W) ∧
      ∀ (n w : T x) (W : (t : ℝ) → T (Φ t x)),
        avParallel e (fun t => Φ t x) p u w W →
        HasDerivAt (fun t => ⟪avArea (mfderiv I₃ I₃ (Φ t) x) n, W t⟫)
          ⟪LinearMap.trace ℝ _ (avGradient X x).toLinearMap • n -
            (avGradient X x).adjoint n, w⟫ 0 := by
  obtain ⟨e,Y,Ψ,he,hx,hY,hk,hΨ,hg,hl⟩ := av_flow_chart hX hε h₀ hf x
  obtain ⟨y,hy,rfl⟩ : ∃ y ∈ e.target, e.symm y = x := ⟨e x,e.map_source hx,e.left_inv hx⟩
  rw [e.right_inv hy] at hl
  have he' := contMDiffOn_of_mem_maximalAtlas he
  have hs := contMDiffOn_symm_of_mem_maximalAtlas he
  let p (t : ℝ) := Ψ t y
  let M (t : ℝ) := fderiv ℝ (Ψ t) y
  let c (t : ℝ) := Φ t (e.symm y)
  let B (t : ℝ) := mfderiv I₃ I₃ (Φ t) (e.symm y)
  have hp₀ : p 0 = y := by rw [show p 0 = Ψ 0 y from rfl, hΨ]; rfl
  have hM₀ : M 0 = ContinuousLinearMap.id ℝ E3 := by unfold M; rw [hΨ, fderiv_id]
  obtain ⟨hp,hM,_⟩ := (av_jet hY hk hΨ hg).2 y
  have hz : ∀ᶠ z in 𝓝 y, X (e.symm z) = chartLift e z (Y z) := by
    have hc : ContinuousAt (fun z : E3 => ((0 : ℝ),z)) y :=
      continuousAt_const.prodMk continuousAt_id
    exact (hc.eventually hl).mono fun _ h => h.2.2.2.1
  have ht : ∀ᶠ t in 𝓝 0, p t ∈ e.target ∧ c t = e.symm (p t) ∧
      HEq (B t ∘L chartLift e y) (chartLift e (p t) ∘L M t) := by
    have hc : ContinuousAt (fun t : ℝ => (t,y)) 0 := continuousAt_id.prodMk continuousAt_const
    exact (hc.eventually hl).mono fun _ h => ⟨h.2.1,h.2.2.1,h.2.2.2.2.2⟩
  refine ⟨e,p,Y y,he,hx,hp₀.trans (e.right_inv hy).symm,hp,?_,?_,?_⟩
  · filter_upwards [ht] with t h
    change c t ∈ e.source ∧ p t = e (c t)
    rw [h.2.1, e.right_inv h.1]
    exact ⟨e.map_target h.1,rfl⟩
  · exact av_extend_test he' hs hy hp₀ (ht.mono fun _ h => h.2.1) (Y y)
  · exact av_area_test he' hs hy (fderiv ℝ Y y) (avGradient X (e.symm y))
      (av_gradient_chart he' hs hX hy (hY.differentiable one_ne_zero y) hz)
      B hp₀ hp hM₀ hM (ht.mono fun _ h => h.2)

end RemovableSingularityLean.LocalGeometry
