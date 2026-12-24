/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDouble
public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
public import RemovableSingularityLean.LocalGeometry.PolarDirection

/-!
# Stopping times at the angular seam

Uniqueness of unit geodesics gives a full turn as a common period of the
position and velocity. One angular translation thus identifies the entire
ray over the left endpoint with the ray over the right endpoint.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped Real

/-- Extend the stopping time to the left endpoint using its positive representative. -/
@[expose] noncomputable def fluxClosedStop (T : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if θ = -π then T π else T θ

theorem flux_stop_seam {S U : Set E3} {p a b : E3} {d δ l : ℝ}
    {A : ℝ × ℝ → E3 × E3} {s : E3 → ℝ} {T : ℝ → ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hδ : 0 < δ) (hl : 0 < l)
    (hA : MassFlowOn S A (Ioo (-δ) (2 * d)))
    (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (ht : ∀ θ ∈ Ioc (-π) π, T θ ∈ Ico (2 * l) (2 * d) ∧
      (∀ t ∈ Ico 0 (2 * d), s (A (t,θ)).1 = l + t ↔ t ≤ T θ) ∧
      (A (T θ,θ)).1 ∈ fluxInterface S s) :
    (∀ t ∈ Ioo (-δ) (2 * d), Function.Periodic (fun θ => A (t,θ)) (2 * π)) ∧
    ∀ θ ∈ Icc (-π) π, fluxClosedStop T θ ∈ Ico (2 * l) (2 * d) ∧
      (∀ t ∈ Ico 0 (2 * d), s (A (t,θ)).1 = l + t ↔ t ≤ fluxClosedStop T θ) ∧
      (A (fluxClosedStop T θ,θ)).1 ∈ fluxInterface S s ∧
      ∃ φ ∈ Ioc (-π) π, fluxClosedStop T θ = T φ ∧
        ∀ t ∈ Ioo (-δ) (2 * d), ∀ u, A (t,u) = A (t,u + (φ - θ)) := by
  have hz : (0 : ℝ) ∈ Ioo (-δ) (2 * d) := ⟨neg_lt_zero.mpr hδ, mul_pos zero_lt_two hd⟩
  have hper (t) (ht' : t ∈ Ioo (-δ) (2 * d)) :
      Function.Periodic (fun θ => A (t,θ)) (2 * π) := by
    intro θ
    have he : A (0,θ + 2 * π) = A (0,θ) := by
      rw [h0, h0, rayDirection, rayDirection, Real.cos_add_two_pi, Real.sin_add_two_pi]
    obtain ⟨hx,hv⟩ := mass_unit_unique hs hp ho isOpen_Ioo isPreconnected_Ioo
      (fun r hr => (hA r hr (θ + 2 * π)).1) (fun r hr => (hA r hr θ).1)
      hz (congrArg Prod.fst he) (congrArg Prod.snd he) t ht'
    exact Prod.ext hx hv
  refine ⟨hper,?_⟩
  intro θ hθ
  obtain ⟨φ,hφ,hstop,hshift⟩ : ∃ φ ∈ Ioc (-π) π, fluxClosedStop T θ = T φ ∧
      ∀ t ∈ Ioo (-δ) (2 * d), ∀ u, A (t,u) = A (t,u + (φ - θ)) := by
    by_cases h : θ = -π
    · refine ⟨π,⟨(neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos,le_rfl⟩,
        ite_eq_left h,fun t ht' u => ?_⟩
      rw [h, sub_neg_eq_add, ← two_mul]
      exact (hper t ht' u).symm
    refine ⟨θ,⟨lt_of_le_of_ne hθ.1 (Ne.symm h),hθ.2⟩,ite_eq_right h,fun t _ u => ?_⟩
    rw [sub_self,add_zero]
  have he (t) (h : t ∈ Ioo (-δ) (2 * d)) : A (t,θ) = A (t,φ) := by
    simpa only [add_comm θ, sub_add_cancel] using hshift t h θ
  obtain ⟨htφ,hmin,hi⟩ := ht φ hφ
  refine ⟨hstop.symm ▸ htφ,?_,?_,φ,hφ,hstop,hshift⟩
  · intro t ht'
    rw [hstop, he t ⟨hz.1.trans_le ht'.1, ht'.2⟩]
    exact hmin t ht'
  rw [hstop, he _ ⟨hz.1.trans_le ((mul_pos zero_lt_two hl).le.trans htφ.1), htφ.2⟩]
  exact hi

end RemovableSingularityLean.IntrinsicFlux
