/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionClassical
public import RemovableSingularityLean.FiniteGenus.DirectionModulus
import RemovableSingularityLean.FiniteGenus.DirectionJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Joint regularity at zero scale

§3. Write the physical scale as a square to work
on an open parameter domain. At zero the height is constant in the base
variables for every nearby direction, so the Hessian estimate extends
to this slice with the same constant.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Metric Set RemovalCriteria NormedSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "Q" => (E3 × ℝ × ℝ)

theorem direction_interior {F : E3 → E3 → ℝ} {C δ : ℝ} {n : E3} {t : ℝ}
    {i : E3 → (Plane →L[ℝ] E3)} {u : Q → C(K,ℝ)} {g : Q → C(K,Plane)}
    (hC : 0 ≤ C) (hm : directionModulus F C) (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hu : ContDiffAt ℝ 1 u (n,0,t)) (hg : ContDiffAt ℝ 1 g (n,0,t))
    (hz : ∀ᶠ d in 𝓝 n, ∀ s : ℝ, u (d,0,s) = ContinuousMap.const K s)
    (hs : ∀ᶠ q : E3 × ℝ in 𝓝 (n,(0 : ℝ)), q.1 ≠ 0 ∧ |q.2| < 1 / 8 ∧
      ∃ j : Plane →ₗᵢ[ℝ] E3, i q.1 = j.toContinuousLinearMap ∧
        (∀ w, ⟪NormedSpace.normalize q.1,w⟫ = 0 ↔ ∃ z, j z = w) ∧
        directionSheet F (NormedSpace.normalize q.1) j q.2 (min δ 1)
          (fun t => u (q.1,q.2,t)) (fun t => g (q.1,q.2,t))) :
    let v := fun p : Q => diskValue (u (p.1,p.2.1^2,p.2.2))
    ∀ b : Plane, ‖b‖ < 1 / 2 →
      ContDiffAt ℝ 1 (Function.uncurry v) ((n,0,t),b) ∧
      ContDiffAt ℝ 1 (Function.uncurry (fun p => gradient (v p))) ((n,0,t),b) := by
  intro v b hb
  let R := fun p : Q => (p.1,p.2.1^2,p.2.2)
  let a : Q := (n,0,t)
  have he : R a = (n,0,t) := by simp [R,a]
  have hR : ContDiffAt ℝ 1 R a := by unfold R; fun_prop
  rw [← he] at hu hg
  have hj : Tendsto (fun p : Q => (p.1,p.2.1^2)) (𝓝 a) (𝓝 (n,(0 : ℝ))) := by
    have hc : Continuous (fun p : Q => (p.1,p.2.1^2)) := by fun_prop
    simpa [a] using (hc.continuousAt (x := a)).tendsto
  have ht' : ∀ᶠ p : Q in 𝓝 a, p.2.2 ∈ Ioo (-1 : ℝ) 1 :=
    continuous_snd.snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
  refine direction_joint hC (hu.comp a hR) (hg.comp a hR) hb ?_ ?_
  · filter_upwards [hj.eventually hs,ht'] with p hp htp y hy
    obtain ⟨_,_,j,_,_,h⟩ := hp
    obtain ⟨_,hd,hc⟩ := h.2 _ htp
    exact ⟨hd y hy, (hc _ (mem_ball_zero_iff.mpr hy)).2.1⟩
  filter_upwards [hj.eventually hs,ht',continuous_fst.continuousAt.eventually hz]
    with p hp htp hzero x hx y hy
  obtain ⟨hd,ha,j,_,ho,h⟩ := hp
  rcases (sq_nonneg p.2.1).eq_or_lt with heq | hpos
  · have hconst : u (p.1,p.2.1^2,p.2.2) = ContinuousMap.const K p.2.2 := by
      rw [← heq, hzero]
    have hess (w : Plane) (hw : ‖w‖ < 1) :
        fderiv ℝ (fderiv ℝ (diskValue (u (p.1,p.2.1^2,p.2.2)))) w = 0 := by
      have hh : diskValue (u (p.1,p.2.1^2,p.2.2)) =ᶠ[𝓝 w] fun _ => p.2.2 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw)] with z hz'
        simp [hconst, diskValue, ball_subset_closedBall hz']
      rw [hh.fderiv.fderiv_eq, fderiv_fun_const, fderiv_zero, Pi.zero_apply]
    have hy' : ‖y‖ < 1 := by
      have hd' := dist_triangle y x 0
      rw [dist_zero_right, dist_zero_right] at hd'
      linarith
    rw [hess y hy', hess x (by linarith), sub_self]
    exact le_trans (le_of_eq (norm_zero (E := Plane →L[ℝ] Plane →L[ℝ] ℝ)))
      (mul_nonneg hC (Real.sqrt_nonneg _))
  refine hm _ j _ _ _ (norm_normalize hd) ho hpos
    ((le_abs_self _).trans_lt ha) (abs_le.mpr (Ioo_subset_Icc_self htp)) ?_ x hx y hy
  intro w hw
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (h.2 _ htp).2.2 w hw
  exact ⟨h₁,h₂,h₃,h₄.trans (min_le_right _ _),h₅⟩

end RemovableSingularityLean.FiniteGenus
