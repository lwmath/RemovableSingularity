/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedBounds
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedCompare
public import RemovableSingularityLean.OneSidedCurvature.TubeWallDifference
import RemovableSingularityLean.OneSidedCurvature.TubeWallInterpolate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Smallness on the new disk from its central separation

§2 and §6. The comparison constant is chosen independently
of the tolerance. Interpolate only inside the region of comparison.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem tube_fixed_small (hN : planarFluxHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {γ ε : ℝ}, γ ∈ Ioo (0:ℝ) 1 → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {T Ω : Set E3}, embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {c e : E3} {i : Plane →ₗᵢ[ℝ] E3} {u v : Plane → ℝ} {a : ℝ},
    0 < a → 2 * a ≤ 1 → closedBall c (2 * a) ⊆ Ω ∩ k →
    ‖e‖ = 1 → (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) →
    tubeWallUnit T c e a i u → tubeWallUnit T c e a i v →
    u 0 = 0 → v 0 ≤ δ →
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4)) →
    (∀ z ∈ ball 0 (4 / 5), v z - u z ≤ C * v 0 ∧ v 0 ≤ C * (v z - u z)) ∧
      tubeWallSmall (v - u) (3 / 4) γ ε := by
  obtain ⟨C,hC,hcomp⟩ := tube_fixed_compare hN he hs hG hk hsub
  refine ⟨C,hC,?_⟩
  intro γ ε hγ hε
  obtain ⟨α,hγα,hα⟩ := exists_between hγ.2
  obtain ⟨K,hK,hbounds⟩ := tube_fixed_bounds he hs hG hk hsub ⟨hγ.1.trans hγα,hα⟩
  obtain ⟨b,hb,hinterp⟩ := tube_wall_interpolate (by norm_num : (0:ℝ) < 3 / 4)
    (by norm_num : (3:ℝ) / 4 < 4 / 5) hγ.1 hγα (add_nonneg hK hK) hε
  have hc : 0 < C := zero_lt_one.trans_le hC
  refine ⟨min (1 / 16) (b / C),lt_min (by norm_num) (div_pos hb hc),?_⟩
  intro T Ω hT hp hstat hstable c e i u v a ha ha' hball hn hi hu hv hu0 hv0 h
  obtain ⟨hv₁,hv₂⟩ := le_min_iff.mp hv0
  have ha₂ : a ≤ 2 * a := by linarith only [ha]
  have hgap := hcomp hT hp hstat hstable ⟨ha,ha₂.trans ha'⟩
    ((closedBall_subset_closedBall ha₂).trans hball) hn hi hu hv hu0 hv₁ h
  refine ⟨hgap,?_⟩
  have hpos : 0 < v 0 := by
    simpa only [hu0,sub_zero] using (h 0 (mem_ball_self zero_lt_one)).2.2.1
  have hbu := hbounds hT hp hstat hstable ha ha' hball hn hi hu (by simp [hu0])
    (fun z hz => (h z hz).1.trans (by norm_num))
  have hbv := hbounds hT hp hstat hstable ha ha' hball hn hi hv
    (by rw [abs_of_pos hpos]; exact hv₁) (fun z hz => (h z hz).2.1)
  let D := ball (0:Plane) (4 / 5)
  have hsub : D ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  let A := fun f : Plane → ℝ => fderiv ℝ (fderiv ℝ f)
  have heq (x) (hx : x ∈ D) : A (v - u) x = A v x - A u x := by
    have H : fderiv ℝ (v - u) =ᶠ[𝓝 x] fderiv ℝ v - fderiv ℝ u := by
      filter_upwards [isOpen_ball.mem_nhds (hsub hx)] with y hy
      exact fderiv_sub ((hv.1 y hy).differentiableAt (by decide)) ((hu.1 y hy).differentiableAt (by decide))
    exact H.fderiv_eq.trans (fderiv_sub
      (((hv.1 x (hsub hx)).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      (((hu.1 x (hsub hx)).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero))
  apply hinterp
  · intro x hx
    refine ⟨(hv.1 x (hsub hx)).sub (hu.1 x (hsub hx)),?_,?_⟩
    · rw [Pi.sub_apply,abs_of_pos (h x (hsub hx)).2.2.1]
      exact (hgap x hx).1.trans ((mul_comm _ _).le.trans ((le_div_iff₀ hc).mp hv₂))
    change ‖A (v - u) x‖ ≤ _
    rw [heq x hx]
    exact (norm_sub_le (A v x) (A u x)).trans (add_le_add (hbv.1 x hx) (hbu.1 x hx))
  intro x hx y hy
  change ‖A (v - u) x - A (v - u) y‖ ≤ _
  rw [heq x hx,heq y hy,add_mul,sub_sub_sub_comm]
  exact (norm_sub_le (A v x - A v y) (A u x - A u y)).trans (add_le_add (hbv.2 x hx y hy) (hbu.2 x hx y hy))

end RemovableSingularityLean.OneSidedCurvature
