/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSideGraphs
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabRegular
import Mathlib.Tactic.Linarith

/-!
# Interior estimates for all sheets of a thin disk tube

§4. The threshold is chosen before the interior
subdisk and regularity exponents, the estimates before the
integrand. The bounds hold on every
sheet in coordinates scaled by the smaller physical radius,
with the central value subtracted for the zeroth order term.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal

open Metric RemovalCriteria InnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1

theorem tube_side_regular {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {M : ℝ} (hM : 0 < M)
    {R s a : ℝ} (hR : 0 < R) (hrs : R < s) (hs₁ : s ≤ 1) (ha : 0 < a) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    ∀ {r m γ : ℝ}, 0 < r → r < 1 → 1 < m → 0 < γ → γ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (Function.uncurry F) (x, n)‖ ≤ M ∧
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, n)‖ ≤ M ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ M) →
    ∀ {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {ρ : ℝ} {S : Set E3} {e : E3} {w : E3 → ℝ} {ε : ℝ},
      let h := graphHeight e w
      let P := i.toContinuousLinearMap.adjoint
      let D := ball p (ρ * R)
      let V := ball p (ρ * s)
      let U := {x : E3 | P x ∈ V ∧ |h x| < ρ * a}
      ρ ∈ Ioc (0 : ℝ) 1 → ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      U ⊆ ball 0 (1/4) →
      (∀ z ∈ V, ContDiffAt ℝ 2 w (i z)) →
      (∀ z ∈ V, ‖fderiv ℝ w (i z)‖ ≤ 1) →
      (∀ z ∈ V, ‖fderiv ℝ (fderiv ℝ w) (i z)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U → stable F S U →
      ε ∈ Ioc (0 : ℝ) d → (∀ x ∈ S, |h x| ≤ ρ * ε) →
      surfaceMeasure E3 S ≤ E (ρ ^ 2 * Real.exp (c / Real.sqrt ε)) →
      let A := {x ∈ S | P x = p}
      A.Finite ∧ ∃ u : E3 → Plane → E3,
        (∀ a ∈ A, u a p = a) ∧
        (∀ a ∈ A, ∀ y ∈ D, u a y ∈ S ∧ P (u a y) = y ∧
          ContDiffAt ℝ 2 (u a) y ∧ ‖fderiv ℝ (u a) y‖ ≤ 2 ∧ u a '' D ∈ 𝓝[S] (u a y)) ∧
        (∀ y ∈ D, ∀ x ∈ S, P x = y → ∃! a, a ∈ A ∧ u a y = x) ∧
        (∀ a ∈ A, ∀ b ∈ A, ⟪e,a⟫ < ⟪e,b⟫ → ∀ y ∈ D, ⟪e,u a y⟫ < ⟪e,u b y⟫) ∧
        ∀ a ∈ A, ∃ v : Plane → ℝ,
        (∀ y ∈ ball 0 1, i p + (ρ * R) • (i y + v y • e) = u a (p + (ρ * R) • y)) ∧
        (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2) ∧
        let B := ball (0 : Plane) r
        let μ := volume.restrict B
        let q := ENNReal.ofReal m
        let U := fun x => v x - v 0
        let P := fun j x => fderiv ℝ v x (basis j)
        let H := fun i j x => fderiv ℝ (fderiv ℝ v) x (basis i) (basis j)
        let T := fderiv ℝ (fderiv ℝ v)
        ∃ g : Fin 2 → Fin 2 → Fin 2 → Plane → ℝ,
          MemLp U q μ ∧ (∀ i j k, MemLp (P j) q μ ∧ MemLp (H i j) q μ ∧ MemLp (g i j k) q μ) ∧
          (∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B →
            ∀ i j k, (∫ x in B, P j x * φ x) = -(∫ x in B, U x * fderiv ℝ φ x (basis j)) ∧
              (∫ x in B, H i j x * φ x) = -(∫ x in B, P j x * fderiv ℝ φ x (basis i)) ∧
              (∫ x in B, g i j k x * φ x) = -(∫ x in B, H i j x * fderiv ℝ φ x (basis k))) ∧
          (∀ x ∈ B, ∀ y ∈ B, ‖T x - T y‖ ≤ C * dist x y ^ γ) ∧
          lpNorm U q μ + (∑ j, lpNorm (P j) q μ) + (∑ i, ∑ j, lpNorm (H i j) q μ) +
            (∑ i, ∑ j, ∑ k, lpNorm (g i j k) q μ) +
            (⨆ x : B, |U x|) + (⨆ x : B, ‖fderiv ℝ v x‖) + (⨆ x : B, ‖T x‖) +
            (⨆ x : B, ⨆ y : B, ‖T x - T y‖ / dist (x : Plane) y ^ γ) ≤ C := by
  obtain ⟨c,d,hc,hd₀,hgraph⟩ := tube_side_graphs hΛ hl hL (show 0 < 16 * M from mul_pos (by norm_num) hM)
     hR hrs hs₁ ha
  refine ⟨c,d,hc,hd₀,?_⟩
  intro r m γ hr hr' hm hγ hγ'
  obtain ⟨C,hC,hreg⟩ := tube_slab_regular hl hM hr hr' hm hγ hγ'
  refine ⟨C,hC,?_⟩
  intro F hb hh hf hell hder
    i p ρ S e w ε h P D V U hρ he hi hu hw hd hww href hs hp hstat hstable hε hheight hμ A
  have hjoint := tube_chord_bounds hh hf hder
  obtain ⟨ho,hwhole⟩ := hgraph hb hh hf hell hjoint
    hρ he hi hu hw hd hww href hs hp hstat hstable hε hheight hμ
  have hu' : U ⊆ Ω := hu.trans (ball_subset_ball (by norm_num))
  have hrho : ρ * R ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hρ.1 hR,(mul_le_of_le_one_left hR.le hρ.2).trans (hrs.le.trans hs₁)⟩
  refine hreg F (fun y hy n hn => (hb y hy n hn).1) hh hf hder hell S hs U ho hu' hstat
    hp.1 he hi ?_ ?_ hrho (hμ.trans_lt ENNReal.ofReal_lt_top) hwhole
  · intro y hy
    rw [← white_projection_split he hi y]
    exact hw _ (hp.1 hy).1
  · intro y hy
    rw [← white_projection_split he hi y]
    exact hd _ (hp.1 hy).1

end RemovableSingularityLean.OneSidedCurvature
