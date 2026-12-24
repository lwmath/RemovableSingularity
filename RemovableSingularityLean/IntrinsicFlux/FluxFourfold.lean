/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPatchCore
public import RemovableSingularityLean.IntrinsicFlux.FluxHigh
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith

/-!
# Uniform curvature bounds on the fourfold balls

§5. The lower bound is automatic at the cap. At exact
contact the radius bound gives the entire curvature window required
by the stationary graph estimate.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open scoped RealInnerProductSpace
local notation "B" => Metric.ball (0 : E3) 1

theorem flux_fourfold {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ k : ℝ, 0 < k ∧ k < 1 / 10 ∧ ∀ {S L : Set E3} {p : E3} {d : ℝ},
      embedded_surface S → FluxPatchStationary F S → p ∈ S → ‖p‖ < 1 / 4 →
      IsCompact L → L ⊆ S → (∀ x ∈ S, D S p x ≤ E d → x ∈ L) →
      0 < d → d ≤ 1 / 8 → (R S d p = d ∨ R S d p * (1 + gapBaseCurvature S p) = 1) →
      ∀ x ∈ S, D S p x ≤ E (4 * (k * R S d p)) →
        d / 2 ≤ R S d p * (1 + gapBaseCurvature S x) ∧
        R S d p * (1 + gapBaseCurvature S x) ≤ 2 := by
  obtain ⟨a,ha,ha',hcore⟩ := flux_patch_core hl hb hh hf hell
  let k := a / 4
  have hk : 0 < k := by unfold k; positivity
  have hk' : k < 1 / 10 := by unfold k; linarith only [ha']
  refine ⟨k,hk,hk',?_⟩
  intro S L p d hs hf' hp hp' hL hLS hm hd hd' he x hx hdist
  have hr := cappedRadius_pos hs hd hp
  have hx0 := RemovalCriteria.gapBaseCurvature_nonneg S x
  have hx1 : 0 < 1 + gapBaseCurvature S x := by positivity
  constructor
  · rcases he with hcap|he
    · rw [hcap]
      linarith only [hd, mul_nonneg hd.le hx0]
    let Q := gapBaseCurvature S p
    obtain ⟨hq,hb',hball⟩ := flux_high hs hd hd' hp he
    have hq0 : 0 < Q := by linarith only [hq]
    have hnear : 4 * (k * R S d p) ≤ a / Q := by
      apply (le_div_iff₀ hq0).mpr
      unfold k
      have hqr : R S d p * Q ≤ 1 := by linarith only [he,hr]
      linarith only [mul_le_mul_of_nonneg_left hqr ha.le]
    have hlow := hcore hs hf' hp hp' hq hL hLS (fun y hy hy' =>
      ⟨hm y hy (hy'.trans (ENNReal.ofReal_le_ofReal (hb'.trans (cappedRadius_le_cap hd.le S p)))),
        hball y hy hy'⟩) x hx (hdist.trans (ENNReal.ofReal_le_ofReal hnear))
    linarith only [mul_le_mul_of_nonneg_left hlow hr.le, he, hr, hd']
  · have hstep := flux_radius_step S d (by positivity) hdist
    have hhalf : R S d p ≤ 2 * R S d x := by
      linarith only [hstep, mul_le_mul_of_nonneg_right hk'.le hr.le,hr]
    have hx' := (le_div_iff₀ hx1).mp (cappedRadius_le_reciprocal hx d)
    linarith only [mul_le_mul_of_nonneg_right hhalf hx1.le, hx']

end RemovableSingularityLean.IntrinsicFlux
