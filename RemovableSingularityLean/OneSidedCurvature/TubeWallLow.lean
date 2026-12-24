/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallHeight
public import RemovableSingularityLean.OneSidedCurvature.TubeWallSection
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabCharts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Low points with controlled capped radius

§4. The tilt threshold follows from the one-sided height
bound Hρ² for all sufficiently small ρ. The relative graph radius
is independent of H. No stationarity or area estimate is used here.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology RemovalCriteria
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_wall_low {L : ℝ} (hL : 0 ≤ L) :
    ∃ a ∈ Ioc (0 : ℝ) (1 / 4), ∀ {H : ℝ}, 0 < H → ∃ δ ∈ Ioc (0 : ℝ) 1,
    ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ} {d ρ : ℝ}
      {i : Plane →ₗᵢ[ℝ] E3}, ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → proper_in S U → x ∈ S → closedBall x ρ ⊆ U →
      ρ ∈ Ioc (0 : ℝ) δ → 0 < d → ρ ≤ cappedRadius S d x →
      (∀ y ∈ S, y ∈ ball x ρ → 0 ≤ graphHeight e w y) → graphHeight e w x ≤ H * ρ ^ 2 →
      let P := i.toContinuousLinearMap.adjoint
      let D := ball (P x) (a * ρ)
      ∃ u : Plane → E3, u (P x) = x ∧ ContinuousOn u D ∧
        ∀ y ∈ D, u y ∈ S ∧ P (u y) = y ∧ u '' D ∈ 𝓝[S] (u y) ∧
          ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 := by
  obtain ⟨a,ha,hsection⟩ := tube_wall_section hL
  obtain ⟨C,hC,hheight⟩ := tube_wall_height hL
  refine ⟨a,ha,?_⟩
  intro H hH
  let δ := min 1 (1 / (2048 * C * H))
  refine ⟨δ,⟨by unfold δ; positivity,min_le_left _ _⟩,?_⟩
  intro S U e x w d ρ i he hi hw hd hm hs hp hx hu hρ hcap hr hpos hh
  have ht : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  refine hsection he hi hw hd hm hs hp hx hu ht hr ?_
  have h := hheight he hw hd hm hs hp hx hu ht hcap hr hpos
  rw [sub_zero] at h
  have hs' := h.trans (mul_le_mul_of_nonneg_left hh hC.le)
  have hc := (le_div_iff₀ (by positivity : 0 < 2048 * C * H)).mp
    (hρ.2.trans (min_le_right _ _))
  have hs'' : tubeTilt S e w x ^ 2 ≤ 1 / 2048 := by
    apply (mul_le_mul_iff_right₀ hρ.1).mp
    linarith only [hs',mul_le_mul_of_nonneg_left hc hρ.1.le]
  by_contra! hge
  have hb := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 32) hge 2
  linarith only [hb,hs'']


end RemovableSingularityLean.OneSidedCurvature
