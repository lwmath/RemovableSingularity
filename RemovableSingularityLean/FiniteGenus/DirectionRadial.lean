/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionFamily
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum

/-!
# Direction estimates away from the unit sphere

Near a given nonzero direction, rescale by the fixed reciprocal of its
length. This linear change preserves the graph and its spatial differential
because the family depends only on the normalized direction. For directions
of length greater than one half it costs at most a factor of two.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Metric Set Filter Topology NormedSpace

local notation "P" => (E3 × E3) × ℝ
local notation "π₂" => ContinuousLinearMap.snd ℝ (E3 × E3) ℝ
local notation "B" => ball (0 : E3) (1 / 4)

variable {F : E3 → E3 → ℝ} {d : E3} {δ ε : ℝ} {V : P → ℝ} {x : E3} {t : ℝ}

private theorem direction_normalized_value (hv : directionFamily F δ V) (hd : d ≠ 0)
    (hx : x ∈ B) (ht : t ∈ Icc (-1 : ℝ) 1) :
    V ((x, d), t) = V ((x, normalize d), t) := by
  obtain ⟨v, h, hb, he⟩ := hv.1 (normalize d) (norm_normalize hd)
  exact (hv.2 d hd v h (fun s hs => hb s (Ioo_subset_Icc_self hs)) t ht x hx).trans
    (he x t).symm

/-- Transfer the regularity and the derivative estimates at the normalized direction
to the original direction, keeping the height projection fixed. -/
theorem direction_radial (hv : directionFamily F δ V) (hd : 1 / 2 < ‖d‖)
    (hx : x ∈ B) (ht : |t| < 1) :
    let q : P := ((x, normalize d), t)
    let z : P := ((x, d), t)
    ContDiffAt ℝ 1 V q → ‖fderiv ℝ V q - π₂‖ < 1 / 16 → |V q - t| < 1 / 8 →
    ContDiffAt ℝ 1 (diskSpatial V) q → ‖diskSpatial V q‖ < ε →
    ‖fderiv ℝ (diskSpatial V) q‖ < ε / 2 →
    ContDiffAt ℝ 1 V z ∧ ‖fderiv ℝ V z - π₂‖ ≤ 1 / 8 ∧ |V z - t| < 1 / 8 ∧
    ContDiffAt ℝ 1 (diskSpatial V) z ∧ ‖diskSpatial V z‖ < ε ∧
    ‖fderiv ℝ (diskSpatial V) z‖ < ε := by
  intro q z hV hDV hval hS hS₀ hDS
  let c := ‖d‖⁻¹
  have hd' : 0 < ‖d‖ := lt_trans (by norm_num) hd
  have hc : 0 < c := inv_pos.mpr hd'
  have hc' : c ≤ 2 := (inv_le_comm₀ hd' two_pos).mpr (by rw [← one_div]; exact hd.le)
  let T : P →L[ℝ] P :=
    ((ContinuousLinearMap.id ℝ E3).prodMap (c • ContinuousLinearMap.id ℝ E3)).prodMap
      (ContinuousLinearMap.id ℝ ℝ)
  have hT : ‖T‖ ≤ 2 := by
    refine T.opNorm_le_of_unit_norm zero_le_two fun w hw => ?_
    have h₁ : ‖w.1‖ ≤ 1 := (norm_fst_le w).trans_eq hw
    have h₂ : ‖w.2‖ ≤ 1 := (norm_snd_le w).trans_eq hw
    change ‖((w.1.1, c • w.1.2), w.2)‖ ≤ 2
    rw [Prod.norm_def, Prod.norm_def, norm_smul_of_nonneg hc.le]
    exact max_le (max_le (((norm_fst_le w.1).trans h₁).trans one_le_two)
      ((mul_le_of_le_one_right hc.le ((norm_snd_le w.1).trans h₁)).trans hc'))
      (h₂.trans one_le_two)
  have he : V =ᶠ[𝓝 z] V ∘ T := by
    have hx' : ∀ᶠ p : P in 𝓝 z, p.1.1 ∈ B :=
      continuousAt_fst.fst.eventually (isOpen_ball.mem_nhds hx)
    have hd₀ : ∀ᶠ p : P in 𝓝 z, p.1.2 ≠ 0 :=
      continuousAt_fst.snd.eventually_ne (norm_pos_iff.mp hd')
    have ht' : ∀ᶠ p : P in 𝓝 z, p.2 ∈ Ioo (-1 : ℝ) 1 :=
      continuousAt_snd.eventually (isOpen_Ioo.mem_nhds (abs_lt.mp ht))
    filter_upwards [hx', hd₀, ht'] with p h₁ h₂ h₃
    have h₄ := Ioo_subset_Icc_self h₃
    change V ((p.1.1, p.1.2), p.2) = V ((p.1.1, c • p.1.2), p.2)
    rw [direction_normalized_value hv h₂ h₁ h₄,
      direction_normalized_value hv (smul_ne_zero hc.ne' h₂) h₁ h₄, normalize_smul_of_pos hc]
  have he' : diskSpatial V =ᶠ[𝓝 z] diskSpatial V ∘ T := by
    filter_upwards [he.eventuallyEq_nhds] with p hp
    have hi : ContinuousAt (fun y : E3 => ((y, p.1.2), p.2)) p.1.1 :=
      (continuousAt_id.prodMk_nhds continuousAt_const).prodMk_nhds continuousAt_const
    exact (hp.comp_tendsto hi).fderiv_eq
  have hz : T z = q := rfl
  rw [← hz] at hV hDV hval hS hS₀ hDS
  refine ⟨(hV.comp z T.contDiff.contDiffAt).congr_of_eventuallyEq he, ?_,
    by rw [he.eq_of_nhds]; exact hval,
    (hS.comp z T.contDiff.contDiffAt).congr_of_eventuallyEq he',
    by rw [he'.eq_of_nhds]; exact hS₀, ?_⟩
  · have hπ : (π₂).comp T = π₂ := rfl
    have hD : fderiv ℝ V z - π₂ = (fderiv ℝ V (T z) - π₂).comp T := by
      rw [he.fderiv_eq, ((hV.differentiableAt one_ne_zero).hasFDerivAt.comp z T.hasFDerivAt).fderiv,
        ContinuousLinearMap.sub_comp, hπ]
    rw [hD]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hDV.le hT (norm_nonneg _) (by norm_num)).trans (by norm_num))
  · rw [he'.fderiv_eq, ((hS.differentiableAt one_ne_zero).hasFDerivAt.comp z T.hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt
      ((mul_le_mul_of_nonneg_left hT (norm_nonneg _)).trans_lt ((lt_div_iff₀ two_pos).mp hDS))

end RemovableSingularityLean.FiniteGenus
