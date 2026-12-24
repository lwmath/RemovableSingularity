/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteDisk
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Keeping the boundary trace on the same local graph

§3. In the tangent coordinates of the central point, the curve
stays on the given branch until its projection can leave the disk.
The open part uses the local inverse and the closed part uses continuity.
This needs no separation estimate between different sheets.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0 : Plane) (1 / 16)

theorem white_trace_lift {T : Set E3} {γ : ℝ → E3} {t : ℝ}
    {m : E3} {i : Plane →ₗᵢ[ℝ] E3} {v : Plane → ℝ}
    (hm : ‖m‖ = 1) (hi : ∀ w, ⟪m,w⟫ = 0 ↔ ∃ z, i z = w)
    (hv : v 0 = 0) (hc : Continuous γ) (ht : γ t = 0)
    (hb : ∀ s, ‖γ s‖ ≤ 2 * |s - t|) (hT : ∀ s, γ s ∈ T)
    (hg : ∀ a ∈ D, ContDiffAt ℝ 2 v a ∧
      ∀ᶠ z in 𝓝 (i a + v a • m), z ∈ T →
        i (i.toContinuousLinearMap.adjoint z) + v (i.toContinuousLinearMap.adjoint z) • m = z) :
    let Q := i.toContinuousLinearMap.adjoint
    ∀ s ∈ ball t (1 / 64), Q (γ s) ∈ ball (0 : Plane) (1 / 32) ∧
      ⟪m, γ s⟫ = v (Q (γ s)) := by
  intro Q
  let G := fun a => i a + v a • m
  let A := ball t (1 / 64)
  have hQ : ‖Q‖ ≤ 1 := by
    unfold Q
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact i.norm_toContinuousLinearMap_le
  have hsmall (s) (hs : s ∈ A) : Q (γ s) ∈ ball (0 : Plane) (1 / 32) := by
    have h : |s - t| < 1 / 64 := by simpa only [A, mem_ball, Real.dist_eq] using hs
    rw [mem_ball_zero_iff]
    have h' := Q.le_of_opNorm_le hQ (γ s)
    linarith [hb s]
  have hD (s) (hs : s ∈ A) : Q (γ s) ∈ D :=
    ball_subset_ball (by norm_num : (1 / 32 : ℝ) ≤ 1 / 16) (hsmall s hs)
  let P := fun s => G (Q (γ s)) = γ s
  have step (s) (hs : s ∈ A) : ∀ᶠ y in 𝓝[A] s, P s ↔ P y := by
    obtain ⟨hv', hloc⟩ := hg _ (hD s hs)
    have hG : ContinuousAt (fun y => G (Q (γ y))) s :=
      (i.continuous.continuousAt.add (hv'.continuousAt.smul continuousAt_const)).comp
        (f := fun y => Q (γ y)) (Q.continuous.comp hc).continuousAt
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases h : P s
    · change ∀ᶠ z in 𝓝 (G (Q (γ s))), z ∈ T → G (Q z) = z at hloc
      rw [show G (Q (γ s)) = γ s from h] at hloc
      filter_upwards [(hc.continuousAt (x := s)).eventually hloc] with y hy
      exact iff_of_true h (hy (hT y))
    · have hne := (hG.ne_iff_eventually_ne hc.continuousAt).mp h
      exact hne.mono fun y hy => iff_of_false h hy
  intro s hs
  have h0 : P t := by simp [P, G, ht, hv]
  have hl := (convex_ball t (1 / 64 : ℝ)).isPreconnected.induction₂'
    (fun x y => P x → P y) (fun x hx => (step x hx).mono fun _ h => ⟨h.mp, h.mpr⟩)
    (fun _ _ _ _ _ _ h h' => h' ∘ h) (mem_ball_self (by norm_num)) hs h0
  refine ⟨hsmall s hs, ?_⟩
  have h : ⟪m, G (Q (γ s))⟫ = v (Q (γ s)) := by
    rw [show G (Q (γ s)) = i (Q (γ s)) + v (Q (γ s)) • m from rfl, inner_add_right,
      (hi _).mpr ⟨_, rfl⟩, real_inner_smul_right, real_inner_self_eq_norm_sq, hm,
      one_pow, mul_one, zero_add]
  rwa [show G (Q (γ s)) = γ s from hl] at h

end RemovableSingularityLean.RemovalCriteria
