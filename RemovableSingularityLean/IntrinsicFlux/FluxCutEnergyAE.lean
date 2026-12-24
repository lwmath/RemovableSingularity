/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCutPlateau
import RemovableSingularityLean.IntrinsicFlux.FluxCutProductAE
import RemovableSingularityLean.IntrinsicFlux.FluxCutSquare
import RemovableSingularityLean.IntrinsicFlux.FluxPatchNorms
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Cost of differentiating the return cutoff

§5. Both tangential derivatives are computed
on the relative domain. The product estimate is almost everywhere,
and its extra term vanishes on the good set.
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


variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {Y : Set E3} {b : ℝ}

theorem flux_cut_energy_ae (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hY : Y ⊆ S ∩ V) (hb : b ∈ Ioc (0:ℝ) (1/8))
    {f : E3 → ℝ} (hl : LocallyLipschitzOn S f) :
    let s := fluxRadius S P d k
    let U := fluxTurnDomain S Y s b
    let χ := fluxTurnCut S Y s b
    let φ := fun z => f z * χ z
    let m := Yᶜ.indicator (fun x => E (f x ^ 2 / s x ^ 2))
    ∀ᵐ p ∂(surfaceMeasure E3).restrict U, fluxEnergy U φ p ≤
      2 * fluxEnergy S f p + E (2 * (80/b)^2) * m p := by
  intro s U χ φ m
  have hu : U ⊆ S := fun _ h => h.1
  obtain ⟨hu',hlip,hpos⟩ := flux_cut_patch hs hsel hY hb
  filter_upwards [ae_restrict_mem (measurableSet_gap_surface hu'),
    flux_cut_product_ae hu' (hl.mono hu) hlip] with p hp hprod
  obtain ⟨ha,hg⟩ := flux_patch_norms hs hp hu (fun _ h => flux_turn_domain_open hs h)
  change ‖gapBaseGradient U φ p‖ ≤ |χ p| * ‖gapBaseGradient U f p‖ +
    |f p| * ‖gapBaseGradient U χ p‖ at hprod
  rw [hg f,hg χ] at hprod
  unfold fluxEnergy
  rw [ha]
  by_cases hy : p ∈ Y
  · obtain ⟨h₁,h₂⟩ := flux_cut_plateau hs hsel hY hb hy
    change χ p = 1 at h₁
    change gapBaseGradient S χ p = 0 at h₂
    rw [h₁,h₂,norm_zero,mul_zero,add_zero,abs_one,one_mul] at hprod
    rw [show φ p = f p by simp [φ,h₁],two_mul]
    exact (ENNReal.ofReal_le_ofReal (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) hprod 2) le_rfl)).trans (le_self_add.trans le_self_add)
  have he : m p = E (f p ^ 2 / s p ^ 2) := indicator_of_mem (show p ∈ Yᶜ from hy) _
  rw [he]
  have hv := flux_cut_range S Y s b p
  exact flux_cut_square ((abs_of_nonneg hv.1).trans_le hv.2) (norm_nonneg _) (norm_nonneg _)
    hprod (flux_cut_near (Y := Y) hs (hu hp) hb (hpos p hp)).2.2

end RemovableSingularityLean.IntrinsicFlux
