/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayIdentity
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxSlice
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The integrated defect term in the radial divergence

§5. The first moment controls the
absolute defect on the open minimizing segments. Removing the
terminal graph preserves parameter measure, so the exact exterior
area formula gives the same bound after summing over the centers.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal Real

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal
local notation "μ₀" => surfaceMeasure E3

private theorem flux_defect_scalar {a L s j : ℝ} (hL : 0 ≤ L) (ha : |a| ≤ L)
    (hs : 0 < s) (hj : 0 ≤ j) (x u : ℝ) :
    ‖x ^ 2 * a / s * u * j‖ₑ ≤ E L * E (x ^ 2 * (|u| / s + u ^ 2)) * E j := by
  rw [Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_nonneg hj,ENNReal.ofReal_mul (abs_nonneg _)]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_mul hL,abs_mul,abs_div,abs_mul,abs_of_nonneg hs.le,
    abs_of_nonneg (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = |a| * (x ^ 2 * (|u| / s)) := by ring
    _ ≤ _ := mul_le_mul ha
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg u)) (sq_nonneg x))
      (mul_nonneg (sq_nonneg x) (div_nonneg (abs_nonneg u) hs.le)) hL

theorem flux_defect_sum {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    {a : E3 → Q → ℝ} {L : ℝ} (hL : 0 ≤ L) :
    let Z := fluxContributing S P V d k
    let I := fun p => fluxParams S P d k p (A p)
    let l := fun p => k * cappedRadius S d p / 20
    let v := fun p => fluxDefectDensity (A p) (a p) f (l p)
    let W₀ := ∫⁻ y in S, fluxEnergy S f y ∂μ₀
    let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
    (∀ p : Z, IntegrableOn (v p) (I p)) →
    (∀ p : Z, ∀ q ∈ I p, |a p q| ≤ L) →
    E svAreaFactor * E |∑' p : Z, ∫ q in I p, v p q| ≤ E L * (D₀ * W₀) := by
  intro Z I l v W₀ D₀ hi ha
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,harea,_,_,_,hfan,_,_,htest⟩ := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hmom,_⟩ := htest hf hbuf
  let s := fluxRadius S P d k
  let w := fun x => E L * fluxMoments S s f x
  have hw := harea w (fun x hx h => hbuf x hx fun he => h (by simp [w,fluxMoments,he]))
  have hsum : (∫⁻ y in fluxOmega S P d k, w y ∂μ₀) ≤ E L * (D₀ * W₀) := by
    unfold w
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hmom _
  refine le_trans ?_ hsum
  rw [hw,← Real.eNorm_eq_ofReal_abs]
  refine mul_le_mul_right ?_ (E svAreaFactor)
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun p => ?_)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal
    (norm_integral_le_integral_norm (μ := volume.restrict (I p)) (v p))).trans ?_
  rw [ofReal_integral_norm_eq_lintegral_eNorm (hi p)]
  obtain ⟨⟨_,_,δ,hδ,_,_,_,hA,h0,_⟩,_,_,_,hstop⟩ := hfan p p.property
  have hl : 0 < l p := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK p.property.1).1))
    (by norm_num)
  have hI : IsSigmaCompact (I p) :=
    flux_params_sigma hs p.property.1 hk hδ hA (fun θ => congrArg Prod.fst (h0 θ))
  have hc : I p =ᵐ[volume] massBeforeCut (I p) := by
    refine ae_eq_set.mpr ⟨(mass_before_cut hI).2,?_⟩
    rw [sdiff_eq_empty.mpr (show massBeforeCut (I p) ⊆ I p from fun _ h => h.1),measure_empty]
  rw [setLIntegral_congr hc,setLIntegral_congr hc]
  obtain ⟨B,hB,he⟩ := (mass_before_cut hI).1
  have hm : MeasurableSet (massBeforeCut (I p)) :=
    he ▸ MeasurableSet.iUnion fun n => (hB n).measurableSet
  refine setLIntegral_mono' hm fun q hq => ?_
  have hθ : q.2 ∈ Ioc (-π) π := hq.1.1.2
  obtain ⟨hT,ht,_,_,herr⟩ := hstop q.2 hθ
  have hq' : q.1 ∈ Ioo (l p) (T p q.2) := by
    rw [← (flux_params_slice hθ hT.2 hl ht).2]
    exact hq
  have hp := hl.trans hq'.1
  have hr : s (A p q).1 = l p + q.1 := hq.1.2
  have hu : fluxError S s (A p q).1 = fluxPolarError (A p) (l p) q :=
    herr q.1 ⟨hp,hq'.2⟩
  unfold w fluxMoments
  dsimp only
  rw [hr,hu]
  exact flux_defect_scalar hL (ha p q hq.1) (add_pos hl hp) (norm_nonneg _) _ _

end RemovableSingularityLean.IntrinsicFlux
