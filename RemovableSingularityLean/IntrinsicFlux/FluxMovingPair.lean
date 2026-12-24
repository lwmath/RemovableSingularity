/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnPath
import RemovableSingularityLean.IntrinsicFlux.FluxTurnProximity
import RemovableSingularityLean.IntrinsicFlux.FluxCirclePair
import RemovableSingularityLean.IntrinsicFlux.FluxStartNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Intrinsic comparison of two turns

§5. Both turns use the same normalized time.
The starting frames and the circular approximations give a uniform
ambient bound. Intrinsic proximity follows throughout the turn.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_moving_pair (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) (1/512))
    {x y p q : E3} {γ η : ℝ → E3}
    (hg : FluxTurnPath S V (fluxRadius S P d k) ν x p δ γ)
    (hh : FluxTurnPath S V (fluxRadius S P d k) ν y q δ η)
    (hr : 0 < fluxRadius S P d k x) (ht : 0 < fluxRadius S P d k y)
    (hxy : D S x y ≤ E (δ*fluxRadius S P d k x))
    (hf : ‖fluxDirection S (fluxRadius S P d k) y‖ = 1)
    (he : ‖fluxDirection S (fluxRadius S P d k) y - fluxDirection S (fluxRadius S P d k) x‖ ≤ δ) :
    let r := fluxRadius S P d k x
    (∀ t ∈ Icc 0 1, dist (γ t) (η t) ≤ 28*δ*r ∧ D S (γ t) (η t) ≤ E (56*δ*r)) ∧
      D S p q ≤ E (56*δ*r) := by
  intro r
  let s := fluxRadius S P d k
  obtain ⟨hg₀,hg₁,hgc,hgm,hga⟩ := hg
  obtain ⟨hh₀,hh₁,hhc,hhm,hha⟩ := hh
  have hx : x ∈ S ∩ V := hg₀ ▸ hgm (left_mem_Icc.mpr zero_le_one)
  have hy : y ∈ S ∩ V := hh₀ ▸ hhm (left_mem_Icc.mpr zero_le_one)
  have hdist := (edist_le_intrinsicEDist _ _ _).trans hxy
  have hdiff := (hsel.2.2.2.2.2.2.2.1 _ hx _ hy).trans hxy
  rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (mul_pos hδ.1 hr).le] at hdist
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff (mul_pos hδ.1 hr).le] at hdiff
  have hδr : δ*r ≤ r/8 := by linarith only [mul_le_mul_of_nonneg_right hδ.2 hr.le,hr]
  have h₂ : s y ≤ 2*r := by
    change |r-s y| ≤ δ*r at hdiff
    linarith only [(abs_le.mp hdiff).1,hδr,show 0 < r from hr]
  obtain ⟨hn,hm,hν'⟩ := flux_start_normal hs hsel hK hν hx hy.1 hr rfl
    ⟨hδ.1,by linarith only [hδ.2]⟩ hxy
  rw [norm_sub_rev] at he
  have hclose (t) (h : t ∈ Icc (0:ℝ) 1) : dist (γ t) (η t) ≤ 28*δ*r := by
    have hc := flux_circle_pair hr ht hdist hdiff hn hm hf he hν' (t*(2*π))
    have h₁ := (hga t h).2
    have h₃ := (hha t h).2
    rw [dist_comm] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₁
      ((dist_triangle _ _ _).trans (add_le_add hc h₃))).trans ?_)
    change 3*r*δ + (19*δ*r + 3*s y*δ) ≤ 28*δ*r
    linarith only [mul_le_mul_of_nonneg_right h₂ hδ.1.le]
  have hbase : D S (γ 0) (η 0) ≤ E (r/8) := by
    rw [hg₀,hh₀]
    exact hxy.trans (ENNReal.ofReal_le_ofReal hδr)
  have hsmall : 28*δ*r < r/16 := by
    change 0 < r at hr
    linarith only [mul_le_mul_of_nonneg_right hδ.2 hr.le,hr]
  have hi := flux_turn_proximity hs hsel hgc hhc hgm (hhm.mono_right inter_subset_left) hr
    (fun t h => (hga t h).1) hbase hsmall hclose
  rw [show 2*(28*δ*r) = 56*δ*r by ring] at hi
  refine ⟨fun t h => ⟨hclose t h,hi t h⟩,?_⟩
  rw [← hg₁,← hh₁]
  exact hi _ (right_mem_Icc.mpr zero_le_one)

end RemovableSingularityLean.IntrinsicFlux
