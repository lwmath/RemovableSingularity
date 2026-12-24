/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallLowMass
import RemovableSingularityLean.OneSidedCurvature.TubeWallExcludeScale
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exclusion on the last remainder

§4. A low point forces a definite area at height at
most twice the shift. A smaller radius pays for this area in the
inverse moment. Both alternatives contradict the final mass bound.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_wall_terminal_mass {p b τ C : ℝ} {S : Set E3} {h : E3 → ℝ}
    (hp : 0 < p) (hτ : 0 < τ) (hs : embedded_surface S)
    (hc : ContinuousOn h S) (hpos : ∀ x ∈ S, 0 < h x)
    (hm : (∫⁻ x in S, E ((h x + τ) ^ (-p)) ∂μ) ≤ E (C * τ ^ (-(p / 2)) * τ ^ (-b))) :
    μ {y ∈ S | h y ≤ 2 * τ} ≤ E (3 ^ p * C * τ ^ (p / 2 - b)) := by
  let L := {y ∈ S | h y ≤ 2 * τ}
  have hl : MeasurableSet L := by
    have hh : Measurable (fun x : S => h x) :=
      (continuousOn_iff_continuous_domRestrict.mp hc).measurable
    have he : L = ((↑) : S → E3) '' {y : S | h y ≤ 2 * τ} := by
      ext x
      exact ⟨fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩⟩
    rw [he]
    exact (measurableSet_gap_surface hs).subtype_image (measurableSet_le hh measurable_const)
  have he : E ((3 * τ) ^ (-p)) * μ L ≤ E (C * τ ^ (-(p / 2)) * τ ^ (-b)) := by
    rw [← setLIntegral_const]
    refine le_trans ?_ ((lintegral_mono_set (show L ⊆ S from fun _ hx => hx.1)).trans hm)
    refine setLIntegral_mono' hl fun x hx => ENNReal.ofReal_le_ofReal ?_
    exact Real.rpow_le_rpow_of_nonpos (add_pos (hpos x hx.1) hτ)
      (by linarith only [hx.2]) (neg_nonpos.mpr hp.le)
  calc
    μ L = E ((3 * τ) ^ p) * (E ((3 * τ) ^ (-p)) * μ L) := by
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← Real.rpow_add (by positivity),
        add_neg_cancel,Real.rpow_zero,ENNReal.ofReal_one,one_mul]
    _ ≤ _ := by
      refine (mul_le_mul_right he _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity),Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hτ.le]
      have hpow : τ ^ (p / 2 - b) = τ ^ p * (τ ^ (-(p / 2)) * τ ^ (-b)) := by
        rw [← Real.rpow_add hτ,← Real.rpow_add hτ]
        congr 1
        ring
      rw [hpow]
      congr 1
      ring

theorem tube_wall_exclude {p b η A C : ℝ} (hb : 0 < b) (hη : 0 < η) (hA : 0 < A)
    (hC : 0 < C) (hp : 2 * max 1 (b / η) < p / 2 - b) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ {S K : Set E3} {x : E3} {d τ : ℝ} {h : E3 → ℝ},
      embedded_surface S → x ∈ S → IsCompact K → K ⊆ S → d ∈ Ioc (0 : ℝ) 1 →
      τ ∈ Ioc (0 : ℝ) ε → ContinuousOn h S → (∀ y ∈ S, 0 < h y) →
      (∀ y ∈ S, dist y x ≤ d → y ∈ K ∧ h y ≤ h x + 2 * dist y x) →
      (∫⁻ y in K, E (cappedRadius S d y ^ (-(2 + η))) ∂μ) ≤ E (A * τ ^ (-b)) →
      (∫⁻ y in S, E ((h y + τ) ^ (-p)) ∂μ) ≤ E (C * τ ^ (-(p / 2)) * τ ^ (-b)) →
      τ < h x := by
  obtain ⟨c,hc,hlow⟩ := tube_wall_low_mass
  obtain ⟨ε,hε,hex⟩ := tube_wall_exclude_scale hc (show 0 < 3 ^ p * C by positivity) hA hb hη hp
  refine ⟨ε,hε,?_⟩
  intro S K x d τ h hs hx hk hks hd hτ hh hpos hloc hinv hm
  by_contra! hle
  obtain ⟨t,ht,hu,hcase⟩ := hlow hs hx hk hks hd hτ.1 hη hloc hle
  have hp' : 0 < p := by linarith only [le_max_left (1:ℝ) (b / η),hp,hb]
  have hu' := hu.trans (tube_wall_terminal_mass hp' hτ.1 hs hh hpos hm)
  have hτ' := hτ.1
  refine hex hτ ht.1 ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu') ?_
  exact hcase.imp_right fun h => (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h.trans hinv)


end RemovableSingularityLean.OneSidedCurvature
