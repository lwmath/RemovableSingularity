/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import Mathlib.Tactic.Linarith

/-!
# Lifting a short path in one of the two patches

§6. The source path has speed at most one. Choose a
parameter at each time using intrinsic coverage. The chord
estimate gives continuity and a speed bound on the other sheet,
independently of the choices of parameters.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set InnerProductSpace LocalGeometry NormedSpace
open scoped RealInnerProductSpace ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1 / 2)

/-- Local path lift with the pointwise relation between the two sheets. -/
@[expose] def tubePathLift (T : Set E3) (x y : E3) (r : ℝ) (L : ℝ≥0)
    (R : E3 → E3 → Prop) : Prop :=
  ∀ {s : ℝ}, 0 ≤ s → s < r → ∀ γ : ℝ → E3, γ 0 = x →
    MapsTo γ (Icc 0 s) T → LipschitzOnWith 1 γ (Icc 0 s) →
    ∃ η : ℝ → E3, η 0 = y ∧ MapsTo η (Icc 0 s) T ∧
      LipschitzOnWith L η (Icc 0 s) ∧ ∀ t ∈ Icc 0 s, R (γ t) (η t)

theorem tube_normal_path {T : Set E3} {g h : Plane → E3} {r : ℝ} {L : ℝ≥0}
    {R : E3 → E3 → Prop}
    (hc : ∀ z, intrinsicEDist T (g 0) z < ENNReal.ofReal r → z ∈ g '' D)
    (hm : ∀ x ∈ D, h x ∈ T ∧ R (g x) (h x))
    (hl : ∀ x ∈ D, ∀ z ∈ D, dist (h x) (h z) ≤ L * dist (g x) (g z)) :
    tubePathLift T (g 0) (h 0) r L R := by
  intro s hs hs' γ hγ hT hLip
  have hex (t) (ht : t ∈ Icc 0 s) : ∃ x ∈ D, g x = γ t := by
    apply hc
    have hsub : Icc (0:ℝ) t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
    have hdist := intrinsicEDist_le_of_lipschitzOnWith ht.1
      (hT.mono_left hsub) (hLip.mono hsub)
    rw [hγ,NNReal.coe_one,one_mul] at hdist
    exact hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hs.trans_lt hs')).mpr
      (ht.2.trans_lt hs'))
  choose! p hp hgp using hex
  have h0 := left_mem_Icc.mpr hs
  refine ⟨h ∘ p,?_,fun t ht => (hm _ (hp t ht)).1,?_,?_⟩
  · have H := hl _ (hp _ h0) 0 (mem_ball_self (by norm_num))
    rw [hgp _ h0,hγ,dist_self,mul_zero] at H
    exact dist_eq_zero.mp (le_antisymm H dist_nonneg)
  · refine LipschitzOnWith.of_dist_le_mul fun x hx z hz => ?_
    have h := hl _ (hp x hx) _ (hp z hz)
    rw [hgp x hx,hgp z hz] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one,one_mul] using hLip.dist_le_mul x hx z hz) L.coe_nonneg)
  · intro t ht
    simpa only [Function.comp_apply,hgp t ht] using (hm _ (hp t ht)).2

end RemovableSingularityLean.OneSidedCurvature
