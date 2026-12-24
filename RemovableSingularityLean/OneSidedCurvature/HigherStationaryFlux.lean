/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherStationaryDefect
public import RemovableSingularityLean.OneSidedCurvature.HigherSpinBound
public import RemovableSingularityLean.OneSidedCurvature.HigherChartDensity
import Mathlib.Tactic.Positivity

/-!
# The angular one-form and its density on actual stationary disks

§4. Use the same weak derivatives on an interior disk
for the flux, its signed divergence and the coercivity and growth
inequalities. The latter hold with constants before all graphs.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open InnerProductSpace Set Metric MeasureTheory Filter Topology LocalGeometry FiniteGenus RemovalCriteria
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1
local notation "B" => ball (0 : Plane)

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "μ" => fun t : ℝ => volume.restrict (B t)

theorem higher_stationary_flux {l : ℝ} (hl : 0 < l)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F J₀ →
    ∀ {S : Set E3} {x : E3},
      embedded_surface S → massStationary F S → x ∈ S → x ∈ ball (0 : E3) (1 / 2) →
    ∃ (X N : Plane → E3) (Q : E3 →L[ℝ] Plane) (E : Fin 2 → Plane → E3) (r R : ℝ)
      (dT : Plane → Fin 2 → Mat),
      let A := higherChartShape Q N E
      let H := fun y => mixedNormalTrace F (X y) (N y)
      let P := fun y => frameHessian (F (X y)) (N y) (fun i => E i y)
      let T := fun y => higherTensor (P y) (A y) (H y)
      let V := fun y => higherV (T y)
      let a := fun y => T y 0 0
      let b := fun y => T y 0 1
      let da := fun y k => dT y k 0 0
      let db := fun y k => dT y k 0 1
      let U₁ := fun y => da y - (2*b y) • higherSpin E y
      let U₂ := fun y => db y + (2*a y) • higherSpin E y
      let θ := fun y => higherAngular (a y) (b y) (V y) (U₁ y) (U₂ y)
      let dθ := fun y =>
        higherAngularDensity (a y) (b y) (V y) (U₁ y) (U₂ y) (higherSpinDensity E y)
      let Z := fun y => higherLog (a y) (b y) (V y) (da y) (db y)
      let Δ := fun y => higherFrameDet (fun i => Q (E i y))
      let G := fun y => higherLift Q E y (Z y)
      let W := fun y => higherTurn Q E y (θ y)
      0 < r ∧ r < R ∧ X 0 = x ∧
      (∀ y ∈ B R, ContDiffAt ℝ 2 X y ∧ ContDiffAt ℝ 1 N y ∧ ‖N y‖ = 1 ∧
        (∀ v, ⟪N y,D X y v⟫ = 0) ∧ X y ∈ S ∩ ball 0 (1 / 2) ∧ Q (X y - x) = y ∧
        (∀ u ∈ 𝓝 y, X '' u ∈ 𝓝[S] (X y)) ∧ (∀ i, ContDiffAt ℝ 1 (E i) y) ∧
        Orthonormal ℝ (fun i => E i y) ∧ (∀ i, ⟪N y,E i y⟫ = 0) ∧
        T y = !![a y, b y; b y, -a y] ∧
        V y = higherSurfaceV F S (X y) ∧ 0 < Δ y ∧ Δ y * joArea X y = 1 ∧
        (∀ i, D X y (Q (E i y)) = E i y)) ∧
      (∀ i j, ContinuousOn (fun y => T y i j) (B R)) ∧
      (∀ k i j, MemLp (fun y => dT y k i j) 4 (μ R) ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B R →
        (∫ y in B R, dT y k i j * φ y) = -(∫ y in B R, T y i j * D φ y (e k))) ∧
      (∀ i, MemLp (fun y => θ y i) 4 (μ r)) ∧ IntegrableOn dθ (B r) ∧
      (∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
        (∫ y in B r, ψ y * dθ y) =
          -(∫ y in B r, D ψ y (e 0) * θ y 1 - D ψ y (e 1) * θ y 0)) ∧
      ∀ᵐ y ∂(μ r), c * ‖G y‖^2 - M * V y ^ 2 ≤ ⟪W y,G y⟫ ∧
        ‖W y‖ ≤ M * (‖G y‖ + V y) ∧ -M * V y ^ 2 ≤ -(Δ y * dθ y) := by
  obtain ⟨L,C,hL,hC,h⟩ := higher_stationary_defect hl hJ₀
  obtain ⟨c,M,hc,hM,hbound⟩ := higher_spin_bound hl hL hC
  refine ⟨c,M,hc,hM,?_⟩
  intro F hb hh hf hell hjoint
    S x hs hstat hx hx'
  obtain ⟨X,N,Q,E,R,t,dT,hR,hRt,h₀,hQ₀,hm,hT,hd,hdef⟩ := h hb hh hf hell hjoint hs hstat hx hx'
  let A := higherChartShape Q N E
  let H := fun y => mixedNormalTrace F (X y) (N y)
  let P := fun y => frameHessian (F (X y)) (N y) (fun i => E i y)
  let T := fun y => higherTensor (P y) (A y) (H y)
  let V := fun y => higherV (T y)
  let a := fun y => T y 0 0
  let b := fun y => T y 0 1
  let da := fun y k => dT y k 0 0
  let db := fun y k => dT y k 0 1
  have hE (y) (hy : y ∈ B t) := (hm y hy).2.2.2.2.2.2.2
  have hJ := higher_chart_density hQ₀ (fun y hy => (hm y hy).1)
    (fun y hy => (hm y hy).2.2.1) (fun y hy => (hm y hy).2.2.2.1)
    (fun y hy => (hm y hy).2.2.2.2.2.1) (fun y hy => (hE y hy).1)
    (fun y hy => (hE y hy).2.1) (fun y hy => (hE y hy).2.2.1)
  have hsub : B R ⊆ B t := ball_subset_ball hRt.le
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  obtain ⟨hθ,hg,hθd⟩ := higher_weak_angular (E := E) hr hrR
    ((hT 0 0).mono hsub) ((hT 0 1).mono hsub)
    (fun k => (hd k 0 0).1) (fun k => (hd k 0 1).1)
    (fun k => (hd k 0 0).2) (fun k => (hd k 0 1).2)
    (fun i y hy => (hE y (hsub hy)).1 i)
  refine ⟨X,N,Q,E,r,R,dT,hr,hrR,h₀,?_,fun i j => (hT i j).mono hsub,hd,hθ,hg,hθd,?_⟩
  · intro y hy
    obtain ⟨hX,hN,hn,ht,hyS,hq,ho,hd,hor,hperp,_,_,htr,hv,_⟩ := hm y (hsub hy)
    obtain ⟨hpos,harea,_,_,hback⟩ := hJ y (hsub hy)
    exact ⟨hX,hN,hn,ht,hyS,hq,ho,hd,hor,hperp,htr,hv,hpos,harea,hback⟩
  have hdef' := hdef.filter_mono (ae_mono (Measure.restrict_mono_set volume
    (show B r ⊆ B R from ball_subset_ball hrR.le)))
  filter_upwards [ae_restrict_mem measurableSet_ball,hdef'] with y hy herr
  have hy' := hsub (ball_subset_ball hrR.le hy)
  obtain ⟨_,hN,hn,_,_,_,_,hEd,_,_,hsym,hell',_,_,hA⟩ := hm y hy'
  have hu := isOpen_ball.eventually_mem hy'
  have hv : V y ^ 2 = 1 + a y ^ 2 + b y ^ 2 := Real.sq_sqrt (by positivity)
  have hres := hbound (Q := Q) (E := E) (N := N) (da := da y) (db := db y)
    hsym hell' (one_le_higherV (T y)) hv hn (hN.differentiableAt one_ne_zero)
    (fun i => (hEd i).differentiableAt one_ne_zero) (hu.mono fun z hz => (hE z hz).2.1)
    (hu.mono fun z hz => (hE z hz).2.2.1) hA herr
  rw [(higher_log_covariant (a y) (b y) (V y) (da y) (db y) (higherSpin E y)).1] at hres
  exact hres

end RemovableSingularityLean.OneSidedCurvature
