/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVHorizontalArea

/-!
# Parallel tests through every initial vector

§2. Test the covariant derivative by pairings with vectors
whose covariant derivatives at zero vanish. Only first-order parallelism
is needed. No chart or trivialization needs to cover the full trajectory.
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

/-- A vector along the curve represented by coordinates v which solve
the parallel transport equation at time zero. Here p is the point path in
the chart e and u is its initial velocity. -/
@[expose] def avParallel (e : OpenPartialHomeomorph N E3) (c : ℝ → N)
    (p : ℝ → E3) (u : E3) {x : N} (w : T x) (W : (t : ℝ) → T (c t)) : Prop :=
  HEq (W 0) w ∧ ∃ v : ℝ → E3,
    HasDerivAt v (-(chartConnection e (p 0) u (v 0))) 0 ∧
    ∀ᶠ t in 𝓝 0, HEq (W t) (chartLift e (p t) (v t))

omit [RiemannianBundle (fun x : N => T x)] [IsManifold I₃ ∞ N] in
private theorem av_test_lift {a b v w : E3} (h : a = b) (h' : v = w) :
    HEq (chartLift e a v) (chartLift e b w) := by
  subst a v
  rfl

omit [RiemannianBundle (fun x : N => T x)] [IsManifold I₃ ∞ N] in
private theorem av_choose_vector (x y : N) (v : T y) : ∃ w : T x, x = y → HEq w v := by
  by_cases h : x = y
  · subst x
    exact ⟨v,fun _ => HEq.rfl⟩
  · exact ⟨0,fun h' => (h h').elim⟩

theorem av_extend_test
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hy : y ∈ e.target) (hp₀ : p 0 = y) (hc : ∀ᶠ t in 𝓝 0, c t = e.symm (p t))
    (u : E3) (w : T (e.symm y)) : ∃ W, avParallel e c p u w W := by
  obtain ⟨a,rfl⟩ := (chartLift_bijective he hs hy).2 w
  obtain ⟨v,hv₀,hv⟩ := av_parallel_test e y u a
  choose W hW using fun t => av_choose_vector (c t) (e.symm (p t)) (chartLift e (p t) (v t))
  refine ⟨W,(hW 0 hc.self_of_nhds).trans (av_test_lift hp₀ hv₀),v,?_,
    hc.mono fun t ht => hW t ht⟩
  rw [hp₀]
  exact hv

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]

theorem av_area_test (he : ContMDiffOn I₃ I₃ ∞ e e.source)
    (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target) (hy : y ∈ e.target)
    (L : End₃) (A : T (e.symm y) →L[ℝ] T (e.symm y))
    (ha : ∀ v, A (chartLift e y v) = chartLift e y (L v + chartConnection e y u v))
    {M : ℝ → End₃} (B : (t : ℝ) → T (e.symm y) →L[ℝ] T (c t))
    (hp₀ : p 0 = y) (hp : HasDerivAt p u 0)
    (hM₀ : M 0 = ContinuousLinearMap.id ℝ E3) (hM : HasDerivAt M L 0)
    (hB : ∀ᶠ t in 𝓝 0, c t = e.symm (p t) ∧
      HEq (B t ∘L chartLift e y) (chartLift e (p t) ∘L M t))
    (n w : T (e.symm y)) (W : (t : ℝ) → T (c t)) (h : avParallel e c p u w W) :
    HasDerivAt (fun t => ⟪avArea (B t) n, W t⟫)
      ⟪LinearMap.trace ℝ _ A.toLinearMap • n - A.adjoint n, w⟫ 0 := by
  obtain ⟨z,rfl⟩ := (chartNormal_bijective he hs hy).2 n
  obtain ⟨hw,v,hv,hW⟩ := h
  rw [hp₀] at hv
  have hw₀ : w = chartLift e y (v 0) :=
    eq_of_heq (hw.symm.trans (hW.self_of_nhds.trans (av_test_lift hp₀ rfl)))
  rw [hw₀]
  exact av_area_rate he hs hy z u L A ha B hp₀ hp hM₀ hM hB v hv W hW

end RemovableSingularityLean.LocalGeometry
