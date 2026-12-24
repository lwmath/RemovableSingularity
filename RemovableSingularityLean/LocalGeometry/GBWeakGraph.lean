/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeak
public import RemovableSingularityLean.LocalGeometry.GBWeakEquation
import RemovableSingularityLean.LocalGeometry.GBWeakHessian
import RemovableSingularityLean.LocalGeometry.GBMomentElliptic
import RemovableSingularityLean.LocalGeometry.GBZygmund
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Interior third derivatives and Hölder regularity

§2. On a graph with bounded Hessian, apply the
linear interior estimates to translated quotients on an intermediate
disk. Choose one integer moment above the requested exponent. The
constants are uniform in the equation, the solution and the step.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology MeasureTheory Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Control the Hessian seminorm and all eight weak third derivatives
of solutions of the nondivergence equation with Lipschitz data. -/
theorem graphbound_linear_interior {r R ν K p γ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hν : 0 < ν) (hK : 0 < K) (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Plane → Mat) (f u : Plane → ℝ),
      (∀ x ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ ball (0 : Plane) R, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) →
      (∀ x ∈ ball (0 : Plane) R, ∀ i j, A x i j = A x j i ∧ |A x i j| ≤ K) →
      (∀ x ∈ ball (0 : Plane) R, ∀ v : Plane,
        ν * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * v i * v j) →
      (∀ x ∈ ball (0 : Plane) R, ∀ y ∈ ball (0 : Plane) R, ∀ i j,
        |A x i j - A y i j| ≤ K * dist x y) →
      (∀ x ∈ ball (0 : Plane) R, ∀ y ∈ ball (0 : Plane) R,
        |f x - f y| ≤ K * dist x y) →
      (∀ x ∈ ball (0 : Plane) R,
        (∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x (e i) (e j)) = f x) →
      let B := ball (0 : Plane) r
      let μ := volume.restrict B
      let q := ENNReal.ofReal p
      (∀ x ∈ B, ∀ y ∈ B, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        C * dist x y ^ γ) ∧
      ∀ i j k : Fin 2,
        let H := fun x => fderiv ℝ (fderiv ℝ u) x (e i) (e j)
        ∃ g : Plane → ℝ, MemLp g q μ ∧ lpNorm g q μ ≤ C ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B →
          (∫ x in B, g x * φ x) = -(∫ x in B, H x * fderiv ℝ φ x (e k)) := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  obtain ⟨a, hra, has⟩ := exists_between hrs
  obtain ⟨n, hn⟩ := exists_nat_gt (max p 2)
  have hpn := (le_max_left _ _).trans hn.le
  have hn' : 2 ≤ n := by exact_mod_cast ((le_max_right _ _).trans hn.le)
  let L := K + 4 * K * K
  have hKL : K ≤ L := le_add_of_nonneg_right (by positivity)
  have hL : 0 < L := hK.trans_le hKL
  obtain ⟨M, d, hm, hd, hz⟩ := graph_zygmund (hr.trans hra) has hν hL
  obtain ⟨B, _, hB⟩ := graphbound_moment_of_zygmund hr hra hν hL hm.le hd n
  obtain ⟨C, hc, hC⟩ := graph_hessian_holder_of_quotients hra hd hK.le hm.le hγ hγ'
  let D := B ^ (n : ℝ)⁻¹ * (volume.real (ball (0 : Plane) r)) ^ (1 / p - 1 / (n : ℝ))
  refine ⟨max C D, hc.trans (le_max_left _ _), ?_⟩
  intro A f u hu hb hsym hell hA hf he
  have hsub : ball (0 : Plane) s ⊆ ball 0 R := ball_subset_ball hsR.le
  have hsym' (x) (hx : x ∈ ball (0 : Plane) s) (i j) :
      A x i j = A x j i ∧ |A x i j| ≤ L :=
    ⟨(hsym x (hsub hx) i j).1, (hsym x (hsub hx) i j).2.trans hKL⟩
  have hA' (x) (hx : x ∈ ball (0 : Plane) s) (y) (hy : y ∈ ball (0 : Plane) s) (i j) :
      |A x i j - A y i j| ≤ L * dist x y :=
    (hA x (hsub hx) y (hsub hy) i j).trans (mul_le_mul_of_nonneg_right hKL dist_nonneg)
  have he' (x) (hx : x ∈ ball (0 : Plane) s) := hell x (hsub hx)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ s + t ≤ R := by
    filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hsR)] with t ht
    exact ⟨ht.1, by linarith [ht.2]⟩
  constructor
  · have hh := hC u (fun x hx => hu x (ball_subset_ball (has.trans hsR).le hx))
    have hg : ∀ x ∈ ball (0 : Plane) r, ∀ y ∈ ball (0 : Plane) r,
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * dist x y ^ γ := by
      apply hh
      intro k
      filter_upwards [ht] with t ht'
      have h := graph_quotient_estimates hK.le ((e).orthonormal.1 k) ht'.1 ht'.2 hu hb hA hf he
      refine ⟨fun x hx => (h x (ball_subset_ball has.le hx)).2.1, ?_⟩
      exact hz A _ (fun x hx => (h x hx).1) (fun x hx => (h x hx).2.1.trans hKL) hsym'
        he' (fun x hx => (h x hx).2.2.1) hA'
    intro x hx y hy
    exact (hg x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro i j k H
    have hcH : ContinuousOn H (ball (0 : Plane) R) := by
      intro x hx
      have h := ((hu x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
        (m := 0) (by norm_num)
      exact ((h.continuousAt.clm_apply continuousAt_const).clm_apply
        continuousAt_const).continuousWithinAt
    have hM : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (∫ x in ball 0 r, |(H (x + t • (e k)) - H x) / t| ^ n) ≤ B := by
      filter_upwards [ht] with t ht'
      have h := graph_quotient_estimates hK.le ((e).orthonormal.1 k) ht'.1 ht'.2 hu hb hA hf he
      have hz' := hz A _ (fun x hx => (h x hx).1) (fun x hx => (h x hx).2.1.trans hKL)
        hsym' he' (fun x hx => (h x hx).2.2.1) hA'
      have hs : ball (0 : Plane) a ⊆ ball 0 s := ball_subset_ball has.le
      have hq := hB A _ (fun x hx => (h x (hs hx)).1)
        (fun x hx => (h x (hs hx)).2.1.trans hKL)
        (fun x hx m l => (hsym' x (hs hx) m l).2) (fun x hx => he' x (hs hx))
        (fun x hx => (h x (hs hx)).2.2.1)
        (fun x hx y hy => hA' x (hs hx) y (hs hy)) hz' i j
      refine le_trans (le_of_eq ?_) hq
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      dsimp only [H]
      rw [(h x (ball_subset_ball hrs.le hx)).2.2.2 (e i) (e j)]
    obtain ⟨g, hg, hgb, htest⟩ := exists_weak_derivative_of_moment hrR hcH hp hn' hpn hM
    exact ⟨g, hg, hgb.trans (le_max_right _ _), htest⟩

end RemovableSingularityLean.LocalGeometry
