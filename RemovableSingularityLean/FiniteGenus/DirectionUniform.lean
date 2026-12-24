/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionRadial
import Mathlib.Tactic.NormNum

/-!
# Uniform estimates for the comparison disks

Compactness of the closed spatial ball, the direction sphere and the height
interval gives a common range for the square root of the scale. Rescaling
the direction then gives the bounds throughout the required open region.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Metric Set Filter Topology NormedSpace

local notation "O" => ball (0 : E3) (1 / 4)
local notation "I" => Icc (-3 / 4 : ℝ) (3 / 4)
local notation "P" => (E3 × E3) × ℝ
local notation "π₂" => ContinuousLinearMap.snd ℝ (E3 × E3) ℝ

/-- Bounds for the height and its spatial differential at a given direction and label. -/
@[expose] def directionEstimates (V : P → ℝ) (ε : ℝ) (z : P) : Prop :=
  ContDiffAt ℝ 1 V z ∧ ‖fderiv ℝ V z - π₂‖ ≤ 1 / 8 ∧ |V z - z.2| < 1 / 8 ∧
  ContDiffAt ℝ 1 (diskSpatial V) z ∧ ‖diskSpatial V z‖ < ε ∧
  ‖fderiv ℝ (diskSpatial V) z‖ < ε

private theorem direction_common_scale {A : ℝ × P → Prop}
    (h : ∀ x ∈ closure O, ∀ n : E3, ‖n‖ = 1 → ∀ t ∈ I,
      ∀ᶠ z : ℝ × P in 𝓝 (0, ((x, n), t)), A z) :
    ∃ r > 0, ∀ b : ℝ, 0 ≤ b → b ≤ r → ∀ x ∈ closure O, ∀ n : E3, ‖n‖ = 1 →
      ∀ t ∈ I, A (b, ((x, n), t)) := by
  let K := (closure O ×ˢ sphere (0 : E3) 1) ×ˢ I
  have hk : IsCompact K :=
    (isBounded_ball.isCompact_closure.prod (isCompact_sphere _ _)).prod isCompact_Icc
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ interior {z | A z} := by
    rintro ⟨b, ⟨x, n⟩, t⟩ ⟨hb : b ∈ ({0} : Set ℝ), ⟨hx, hn⟩, ht⟩
    rw [mem_singleton_iff] at hb
    subst b
    exact mem_interior_iff_mem_nhds.mpr (h x hx n (mem_sphere_zero_iff_norm.mp hn) t ht)
  obtain ⟨U, W, hu, _, hu₀, hw, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hsub
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp
    (hu.mem_nhds (hu₀ (mem_singleton _)))
  refine ⟨r, hr, ?_⟩
  intro b hb hbr x hx n hn t ht
  have hbU : b ∈ U :=
    hrU (by rwa [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hb])
  have hw' : ((x, n), t) ∈ W := hw ⟨⟨hx, mem_sphere_zero_iff_norm.mpr hn⟩, ht⟩
  exact interior_subset (hprod (show (b, ((x, n), t)) ∈ U ×ˢ W from ⟨hbU, hw'⟩))

/-- A single positive upper bound on the scale works for all directions of length
greater than one half and all heights in the closed interval. -/
theorem direction_uniform {F : E3 → E3 → ℝ} {δ ε : ℝ}
    (hloc : ∀ x ∈ closure O, ∀ n : E3, ‖n‖ = 1 → ∀ t ∈ I,
      ∀ᶠ z : ℝ × P in 𝓝 (0, ((x, n), t)), z.2.1.1 ∈ O → ∀ V : P → ℝ,
        directionFamily (fun x => F (z.1 ^ 2 • x)) δ V →
        ContDiffAt ℝ 1 V z.2 ∧ ‖fderiv ℝ V z.2 - π₂‖ < 1 / 16 ∧ |V z.2 - z.2.2| < 1 / 8 ∧
        ContDiffAt ℝ 1 (diskSpatial V) z.2 ∧ ‖diskSpatial V z.2‖ < ε ∧
        ‖fderiv ℝ (diskSpatial V) z.2‖ < ε / 2) :
    ∃ ρ > 0, ∀ h : ℝ, 0 < h → h ≤ ρ → ∀ V : P → ℝ,
      directionFamily (fun x => F (h • x)) δ V →
      ∀ p : E3 × E3, p.1 ∈ O → 1 / 2 < ‖p.2‖ → ∀ t ∈ I, directionEstimates V ε (p, t) := by
  obtain ⟨r, hr, hscale⟩ := direction_common_scale hloc
  refine ⟨r ^ 2, sq_pos_of_pos hr, ?_⟩
  intro h hh hhr V hv p hx hd t ht
  have hd' : p.2 ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hd)
  have ht' : |t| < 1 := abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num) ht.1,
    lt_of_le_of_lt ht.2 (by norm_num)⟩
  have hs := hscale (Real.sqrt h) (Real.sqrt_nonneg h) (Real.sqrt_le_iff.mpr ⟨hr.le, hhr⟩)
    p.1 (subset_closure hx) (normalize p.2) (norm_normalize hd') t ht hx V
  have hv' : directionFamily (fun x => F (Real.sqrt h ^ 2 • x)) δ V := by
    rwa [Real.sq_sqrt hh.le]
  obtain ⟨hV, hDV, hval, hS, hS₀, hDS⟩ := hs hv'
  exact direction_radial hv hd hx ht' hV hDV hval hS hS₀ hDS

end RemovableSingularityLean.FiniteGenus
