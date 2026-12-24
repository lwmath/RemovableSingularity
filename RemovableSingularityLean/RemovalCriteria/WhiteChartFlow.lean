/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Flow
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Returning a coordinate variation to the manifold

§2 and §3. Write a compactly supported ambient field in
coordinates. A Euclidean flow of this field then gives an ambient flow
whose images in the chart agree with the Euclidean deformations.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Bundle Set Filter
open scoped Bundle ContDiff Manifold Topology

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  {e : OpenPartialHomeomorph N E3} {W : Set N}
  {X : (x : N) → TangentSpace I₃ x} {Y : (y : E3) → TangentSpace I₃ y}

/-- In coordinates, a C¹ field supported compactly inside the chart
extends by zero to a C¹ field on Euclidean space. -/
theorem white_chart_field (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hc : IsCompact (closure W)) (hw : closure W ⊆ e.source)
    (hs : closure {x | X x ≠ 0} ⊆ W) :
    ∃ Y : (y : E3) → TangentSpace I₃ y,
      ContMDiff I₃ (I₃).tangent 1 (fun y => TotalSpace.mk' E3 y (Y y)) ∧
      closure {y | Y y ≠ 0} ⊆ e '' W ∧
      ∀ y ∈ e.target, mfderiv I₃ I₃ e.symm y (Y y) = X (e.symm y) := by
  classical
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hinv (y) (hy : y ∈ e.target) : (mfderiv I₃ I₃ e.symm y).IsInvertible :=
    ⟨hd.symm.mfderiv hy, rfl⟩
  let Y : (y : E3) → TangentSpace I₃ y :=
    fun y => if y ∈ e.target then VectorField.mpullback I₃ I₃ e.symm X y else 0
  have hyX (y) (hy : y ∈ e.target) : Y y = VectorField.mpullback I₃ I₃ e.symm X y :=
    ite_eq_left hy
  have hK : IsCompact (closure {x | X x ≠ 0}) :=
    hc.of_isClosed_subset isClosed_closure (hs.trans subset_closure)
  have hK' : IsCompact (e '' closure {x | X x ≠ 0}) :=
    hK.image_of_continuousOn (e.continuousOn.mono (hs.trans (subset_closure.trans hw)))
  have hsY : closure {y | Y y ≠ 0} ⊆ e '' W := by
    refine Subset.trans (closure_minimal ?_ hK'.isClosed) (Set.image_mono hs)
    intro y hy
    by_cases h : y ∈ e.target
    · refine ⟨e.symm y, subset_closure ?_, e.right_inv h⟩
      intro hz
      apply hy
      rw [hyX y h, VectorField.mpullback_apply, hz, map_zero]
    · exact (hy (ite_eq_right h)).elim
  refine ⟨Y, ?_, hsY, fun y hy => ?_⟩
  · intro y
    by_cases h : y ∈ e.target
    · have hpb := ContMDiffAt.mpullback_vectorField_preimage (V := X) (f := e.symm)
        (hX (e.symm y)) (contMDiffAt_symm_of_mem_maximalAtlas he h) (hinv y h) (by simp)
      apply hpb.congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds h] with z hz
      rw [hyX z hz]
    · have hz : y ∉ closure {y | Y y ≠ 0} :=
        fun hy => h (e.mapsTo.image_subset (Set.image_mono (subset_closure.trans hw) (hsY hy)))
      have hzero : ContMDiffAt I₃ (I₃).tangent 1
          (fun z : E3 => TotalSpace.mk' E3 z (0 : TangentSpace I₃ z)) y :=
        Bundle.contMDiffAt_zeroSection ℝ (fun z : E3 => TangentSpace I₃ z)
      apply hzero.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with z hz'
      rw [show Y z = 0 from Classical.byContradiction fun hn => hz' (subset_closure hn)]
  · rw [hyX y hy, VectorField.mpullback_apply, (hinv y hy).self_apply_inverse]

omit [IsManifold I₃ ∞ N] in
private theorem white_chart_curve {γ : ℝ → E3} {s : Set ℝ}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hYX : ∀ y ∈ e.target, mfderiv I₃ I₃ e.symm y (Y y) = X (e.symm y))
    (hγ : IsMIntegralCurveOn γ Y s) (htarget : MapsTo γ s e.target) :
    IsMIntegralCurveOn (e.symm ∘ γ) X s := by
  intro t ht
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas he (htarget ht)).mdifferentiableAt (by simp)
  apply (hd.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  change ℝ at a
  change mfderiv I₃ I₃ e.symm (γ t) (a • Y (γ t)) = a • X (e.symm (γ t))
  rw [map_smul, hYX _ (htarget ht)]

omit [IsManifold I₃ ∞ N] in
/-- Conjugate the Euclidean flow by the chart and fix every point
outside its source. Taking images and passing to coordinates commute. -/
theorem white_chart_flow {ε : ℝ} {Ψ : ℝ → E3 → E3}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hY : ContMDiff I₃ (I₃).tangent 1 (fun y => TotalSpace.mk' E3 y (Y y)))
    (hsY : closure {y | Y y ≠ 0} ⊆ e.target)
    (hsX : closure {x | X x ≠ 0} ⊆ e.source)
    (hYX : ∀ y ∈ e.target, mfderiv I₃ I₃ e.symm y (Y y) = X (e.symm y))
    (h0 : Ψ 0 = id) (hf : ∀ y, IsMIntegralCurveOn (fun t => Ψ t y) Y (Ioo (-ε) ε)) :
    ∃ Φ : ℝ → N → N, Φ 0 = id ∧
      (∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε)) ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ T : Set N,
        Ψ t '' (e '' (T ∩ e.source)) = e '' ((Φ t '' T) ∩ e.source) := by
  classical
  let Φ : ℝ → N → N := fun t x => if x ∈ e.source then e.symm (Ψ t (e x)) else x
  have htarget (y) (hy : y ∈ e.target) : MapsTo (fun t => Ψ t y) (Ioo (-ε) ε) e.target := by
    intro t ht
    have hm : Ψ t y ∈ Ψ t '' (univ ∩ e.target) :=
      ⟨y, ⟨mem_univ _, hy⟩, rfl⟩
    rw [← variation_flow_inter hY h0 hf hsY ht] at hm
    exact hm.2
  refine ⟨Φ, ?_, ?_, ?_⟩
  · funext x
    by_cases hx : x ∈ e.source
    · exact (ite_eq_left hx).trans (by rw [h0, id_eq, e.left_inv hx]; rfl)
    · exact ite_eq_right hx
  · intro x
    by_cases hx : x ∈ e.source
    · simp only [Φ, ite_eq_left hx]
      exact white_chart_curve he hYX (hf _) (htarget _ (e.map_source hx))
    · have hz : X x = 0 := Classical.byContradiction fun hn => hx (hsX (subset_closure hn))
      simp only [Φ, ite_eq_right hx]
      exact (isMIntegralCurve_const hz).isMIntegralCurveOn _
  · intro t ht T
    have heq (x) (hx : x ∈ e.source) : Φ t x ∈ e.source ∧ e (Φ t x) = Ψ t (e x) := by
      have hy : Ψ t (e x) ∈ e.target := htarget _ (e.map_source hx) ht
      rw [show Φ t x = e.symm (Ψ t (e x)) from ite_eq_left hx]
      exact ⟨e.map_target hy, e.right_inv hy⟩
    ext y
    constructor
    · rintro ⟨_, ⟨x, ⟨hx, hxs⟩, rfl⟩, rfl⟩
      exact ⟨Φ t x, ⟨⟨x, hx, rfl⟩, (heq x hxs).1⟩, (heq x hxs).2⟩
    · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hxs⟩, rfl⟩
      have hsrc : x ∈ e.source := by
        by_contra hn
        exact hn ((show Φ t x = x from ite_eq_right hn) ▸ hxs)
      exact ⟨e x, ⟨x, ⟨hx, hsrc⟩, rfl⟩, (heq x hsrc).2.symm⟩

end RemovableSingularityLean.RemovalCriteria
