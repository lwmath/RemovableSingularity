/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCutCost
public import RemovableSingularityLean.Weights.BandMomentMargins
public import RemovableSingularityLean.Weights.BandCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The unpartitioned cutoff in the last band

§6 and §7. Use the constant partition with one
member. Its derivative cost vanishes and only the end regions and
the inner strip contribute.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
open Real


theorem radial_cutoff {S : Set E3} {M : ℝ} {j : ℕ} (δ : ℕ → ℝ)
    (hs : embedded_surface S) (hp : proper_in S P₀) (hj : 0 < j) (hM : 400*j+8 ≤ M) :
    let V := countCore S M δ j
    let d := relativeCurvatureRadius S
    let E := {x ∈ V | M/4 ≤ |logRadius x-M|}
    let T := {x ∈ V | d x ≤ 2*bandCutoff (δ j*M)}
    ∃ χ : E3 → ℝ, LocallyLipschitzOn S χ ∧ (∀ x ∈ S, χ x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ countInterior S M δ j, χ x = 1) ∧
      (∀ x ∈ S, x ∉ V → χ =ᶠ[𝓝[S] x] fun _ => 0) ∧
      ∀ᵐ x ∂(μ).restrict V, ‖x‖^2 * ‖gapBaseGradient S χ x‖^2 ≤
        1024 * (E.indicator (fun _ => 1) x + T.indicator (fun y => d y^(-2:ℝ)) x) := by
  intro V d E T
  let L := bandCutoff (δ j*M)
  have hL : 0 < L := exp_pos _
  obtain ⟨a,b,ha,hb,hr,hd⟩ := band_moment_margins hM hL
  let χ := fun x => a (logRadius x) * b (d x)
  refine ⟨χ,(band_moment_cut_product hs hp ha hb).1,?_,?_,?_,?_⟩
  · intro x _
    have h₁ := (hr (logRadius x)).1
    have h₂ := (hd (d x)).1
    exact ⟨mul_nonneg h₁.1 h₂.1,(mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2⟩
  · intro x hx
    have h := hx.2.resolve_left hj.ne'
    unfold χ
    rw [(hr _).2.2.2.1 (by linarith only [hx.1.2.2.1]) (by linarith only [hx.1.2.2.2]),
      (hd _).2.2.2.1 h.le,one_mul]
  · intro x hx hx'
    have hc : ContinuousWithinAt logRadius S x :=
      ((continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr (hp.1 hx).2)).neg).continuousWithinAt
    have hc' : ContinuousWithinAt d S x := initial_radius_continuous hs hp x hx
    filter_upwards [hc.eventually (gt_mem_nhds (show logRadius x < logRadius x+1 by linarith)),
      hc.eventually (lt_mem_nhds (show logRadius x-1 < logRadius x by linarith)),
      hc'.eventually (gt_mem_nhds (show d x < d x+L/2 by linarith))] with y hy hy' hy''
    by_contra hn
    obtain ⟨h₁,h₂⟩ := (hr _).2.2.1 (left_ne_zero_of_mul (show χ y ≠ 0 from hn))
    have h₃ := (hd _).2.2.1 (right_ne_zero_of_mul (show χ y ≠ 0 from hn))
    apply hx'
    refine ⟨⟨hx,norm_pos_iff.mpr (hp.1 hx).2,?_,?_⟩,Or.inr ?_⟩
    · linarith only [hy,h₁]
    · linarith only [hy',h₂]
    change L < d x
    change 3*L/2 < d y at h₃
    linarith only [h₃,hy'']
  have hV := count_core_measurable hs hp M δ j
  have hrad : (μ).restrict V ≪ (surfaceMeasure E3).restrict V := by
    rw [radialMeasure,restrict_withDensity hV]
    exact withDensity_absolutelyContinuous _ _
  have hsub : V ⊆ S := fun _ hx => hx.1.1
  have hae := ae_restrict_of_ae_restrict_of_subset hsub (initial_radius_ae hs hp).2
  filter_upwards [ae_restrict_mem hV,hrad.ae_le hae] with x hx hdx
  have hxS := hsub hx
  have hpos : 0 < d x := hL.trans (hx.2.resolve_left hj.ne')
  obtain ⟨ha₀,ha₁,_,_,ha₂⟩ := hr (logRadius x)
  obtain ⟨hb₀,hb₁,_,_,hb₂⟩ := hd (d x)
  have hc : ContDiff ℝ 1 (fun _ : ℝ => (1:ℝ)) := contDiff_const
  have hu := (band_moment_cut_cost (M := M) (N := 1) (B := 0) hs hp ha hb hc hL
    (le_refl 2) hxS hdx hpos ha₀ ha₁ ha₂ hb₀ hb₁ hb₂ (by simp) (by simp)).2
  simpa [χ,d,E,T,Set.indicator,hx,hxS,L,norm_smul,mul_pow] using hu


end RemovableSingularityLean.StableRemoval
