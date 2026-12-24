/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelNull
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelCoarea
import RemovableSingularityLean.IntrinsicFlux.FluxRegularJacobi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.NormNum

/-!
# Coarea for exterior weights measurable in surface area

§5. The positive Jacobi factor transfers exceptional
sets from the exterior to each open fan, including for weights
obtained by almost everywhere differentiation.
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
local notation "D" => fderiv ℝ

theorem flux_level_patch {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {p : E3} (hp : p ∈ fluxContributing S P V d k) :
    let I := fluxParams S P d k p (A p)
    let X := fun q => (A p q).1
    InjOn X (massBeforeCut I) ∧ ∀ w : E3 → ℝ≥0∞,
      AEMeasurable w ((surfaceMeasure E3).restrict (fluxOmega S P d k)) →
      AEMeasurable (fun q => w (X q)) (volume.restrict (massBeforeCut I)) := by
  intro I X
  obtain ⟨_,hcut,_,_⟩ := flux_level_slice hs hd hk hsel hp
  obtain ⟨_,hPK,_,hsep,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  have hPS : P ⊆ S := hPK.trans inter_subset_left
  obtain ⟨a,b,δ,hδ,ha,hb,hab,hA,h0,hinj⟩ := (hfan p hp).1
  have hu (θ) : X (0,θ) = p := congrArg Prod.fst (h0 θ)
  have hpos : ‖(p : E3)‖ < 1 / 4 := mem_ball_zero_iff.mp (hK (hPK hp.1).2)
  obtain ⟨j,_,hj,_⟩ :=
    flux_regular_jacobi hs hproper ho hpos hδ hd hd' hG hsmall hA h0 ha hb hab hGauss
  have hI : IsSigmaCompact (I) := flux_params_sigma hs hp.1 hk hδ hA hu
  have hl := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp.1)))
    (by norm_num : (0 : ℝ) < 20)
  have hsub : I ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π :=
    fun _ h => ⟨⟨hl.trans h.1.1.1,h.1.1.2⟩,h.1.2⟩
  have hgram (q) (hq : q ∈ I) := hj q.2 q.1 (Ioo_subset_Ico_self (hsub hq).1)
  have he (q) (hq : q ∈ I) : fluxPolarDensity (A p) q = j q := by
    obtain ⟨_,_,hh,_,hl'⟩ := hgram q hq
    rw [real_inner_self_eq_norm_sq] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) ((half_pos (hsub hq).1.1).le.trans hl')).mp hh
  have hc' : ContinuousOn (X) (I) := fun q hq =>
    (hA.position ⟨(neg_lt_zero.mpr hδ).trans (hsub hq).1.1,hq.1.1.2⟩ q.2).1.continuousAt.continuousWithinAt
  have hm' : MeasurableSet (I) := by
    obtain ⟨B,hB,h⟩ := hI
    rw [← h]
    exact MeasurableSet.iUnion fun n => (hB n).measurableSet
  have hx := flux_image_exterior hs hPS hp.1 hd hk hsep hδ hA hu
  have hmeas : Measurable (fluxPolarDensity (A p)) :=
    (measurable_fderiv_apply_const ℝ (X) (0,1)).norm
  have hf := flux_fan_area (j := fluxPolarDensity (A p)) hs hproper ho hδ hA h0 hinj hI hsub
    (fun q hq => flux_params_distance hs hPS hp.1 hk hδ hA hu hq) (fun q hq => by
      obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hgram q hq
      dsimp only
      rw [he q hq]
      exact ⟨h₁,h₂,h₃,h₄⟩)
  refine ⟨hf.1,fun w hw => ?_⟩
  rw [← Measure.restrict_congr_set hcut]
  refine flux_level_null hm' hc' (image_subset_iff.mp hx) hmeas ?_ ?_ hw
  · intro q hq
    rw [he q hq]
    exact (half_pos (hsub hq).1.1).trans_le (hgram q hq).2.2.2.2
  exact hf.2

theorem flux_level_area {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {w : E3 → ℝ≥0∞} (hbuf : ∀ x ∈ S, w x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (hw : AEMeasurable w ((surfaceMeasure E3).restrict (fluxOmega S P d k))) :
    let Z := fluxContributing S P V d k
    let l := fun p => k * cappedRadius S d p / 20
    let g := fun p => fluxLevelIntegral (A p) (T p) (l p) w
    (∀ p : Z, AEMeasurable (g p) volume) ∧
    (∫⁻ x in fluxOmega S P d k, w x ∂surfaceMeasure E3) =
      E svAreaFactor * ∫⁻ r, ∑' p : Z, g p r := by
  intro Z l g
  refine flux_level_coarea hs hd hk hsel hbuf ?_
  intro p
  exact (flux_level_patch hs hproper ho hd hd' hk hK hsel hG hsmall hGauss p.property).2 w hw

end RemovableSingularityLean.IntrinsicFlux
