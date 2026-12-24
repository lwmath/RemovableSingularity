/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellWeak
public import RemovableSingularityLean.Weights.BandMomentCellBalance
public import RemovableSingularityLean.Weights.BandMomentCellTest
import RemovableSingularityLean.Weights.BandPullback
import RemovableSingularityLean.Weights.BandRetract
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Cancellation in the volume error

§7. The zero set is handled by local minima of all three
nonnegative tests. Elsewhere in the closed cores we compare their germs.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius

variable {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

local notation "μ" => surfaceMeasure E3

@[expose] noncomputable def bandMomentDefect (S : Set E3) (Y : E3 → E3)
    (b g : E3 → ℝ) (x : E3) : ℝ :=
  g x * b x - ⟪Y x,gapBaseGradient S g x⟫

theorem band_moment_defect_germ {x : E3} {g h : E3 → ℝ} (hx : x ∈ S)
    (he : g =ᶠ[𝓝[S] x] h) (Y : E3 → E3) (b : E3 → ℝ) :
    bandMomentDefect S Y b g x = bandMomentDefect S Y b h x := by
  simp only [bandMomentDefect,he.self_of_nhdsWithin hx,gapBaseGradient,gapTangentialGradient,
    gradientWithin,he.fderivWithin_eq_of_mem hx]

theorem band_moment_defect_zero (hs : embedded_surface S)
    {x : E3} (hx : x ∈ S) (hx' : 0 < ‖x‖)
    {f z : E3 → ℝ} (hz : ∀ y, 0 ≤ 1 + z y)
    {u : ℕ → E3 → ℝ} (hu : ∀ n y, u n y ∈ Icc (0:ℝ) 1) (hf : f x = 0)
    (Y : E3 → E3) (b : E3 → ℝ) :
    let a := bandMomentDefect S Y b (fun y => f y^2)
    let e := bandMomentDefect S Y b (fun y => f y^2 * (1 + z y))
    let g := fun n => bandMomentDefect S Y b (fun y => f y^2 * (1 + u n y * z y))
    a x = e x ∧ ∀ n, g n x = a x := by
  have ht (w : E3 → ℝ) (hw : ∀ y, 0 ≤ w y) (hw' : w x = 0) :
      bandMomentDefect S Y b w x = 0 := by
    rw [bandMomentDefect,band_moment_zero_gradient hs hx hx' (fun y _ => hw y) hw']
    simp [hw']
  have ha := ht (fun y => f y^2) (fun _ => sq_nonneg _) (by simp [hf])
  have he := ht (fun y => f y^2 * (1 + z y))
    (fun y => mul_nonneg (sq_nonneg _) (hz y)) (by simp [hf])
  refine ⟨ha.trans he.symm,fun n => Eq.trans ?_ ha.symm⟩
  apply ht _ _ (by simp [hf])
  intro y
  apply mul_nonneg (sq_nonneg _)
  linarith only [(hu n y).2,mul_nonneg (hu n y).1 (hz y)]

theorem band_moment_defect_core {x : E3} (hx : x ∈ S) (hd : 0 < d) (hk : 0 < k)
    (hs : embedded_surface S) (hsel : FluxTurnSelection S V K H d k P A T)
    {u : ℕ → E3 → ℝ}
    (hu : ∀ n, ∀ p ∈ fluxContributing S P V d k, ∀ θ ∈ Θ, ∀ t ∈ Ioo 0 (T p θ),
      u n (A p (t,θ)).1 = bandMomentTaper (k * R S d p / 20) n (T p θ) t)
    (hbuf : closedBall x (13/4*d) ⊆ V) (hnot : x ∉ fluxOmega S P d k)
    (F : E3 → E3 → ℝ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 < ψ s) (f : E3 → ℝ)
    (Y : E3 → E3) (b : E3 → ℝ) :
    let z := fun y => ψ (fluxAdjustedRadius F S P d k y) / ψ (fluxRadius S P d k y) - 1
    let a := bandMomentDefect S Y b (fun y => f y^2)
    let e := bandMomentDefect S Y b (fun y => f y^2 * (1 + z y))
    let g := fun n => bandMomentDefect S Y b (fun y => f y^2 * (1 + u n y * z y))
    (a x = e x ∧ ∀ n, g n x = a x) ∨ ∀ n, u n x = 1 ∧ g n x = e x := by
  intro z a e g
  rcases band_moment_cell_core hs hd hk hsel hu hx hbuf hnot F with he|he
  · have hz : z =ᶠ[𝓝[S] x] fun _ => 0 := by
      filter_upwards [he] with y hy
      simp only [z,hy,div_self (hψ _).ne',sub_self]
    left
    constructor
    · apply band_moment_defect_germ hx
      filter_upwards [hz] with y hy
      simp [hy]
    intro n
    apply band_moment_defect_germ hx
    filter_upwards [hz] with y hy
    simp [hy]
  right
  intro n
  refine ⟨(he n).self_of_nhdsWithin hx,band_moment_defect_germ hx ?_ _ _⟩
  filter_upwards [he n] with y hy
  simp [hy]

end RemovableSingularityLean.Weights
