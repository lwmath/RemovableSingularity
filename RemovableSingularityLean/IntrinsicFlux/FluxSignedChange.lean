/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSignedImage
public import RemovableSingularityLean.IntrinsicFlux.FluxSignedArea
import RemovableSingularityLean.IntrinsicFlux.FluxRegularJacobi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.NormNum

/-!
# Signed change of variables on the exterior

§5. The angular speed is positive
on the selected cells. Recover the measurable integrand by dividing
the pullback density by this speed. The support buffer gives coverage
only where needed.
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

theorem flux_signed_change {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {w : E3 → ℝ} (hbuf : ∀ x ∈ S, w x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let Z := fluxContributing S P V d k
    let I := fun p => fluxParams S P d k p (A p)
    ∀ v : Z → Q → ℝ, (∀ p : Z, IntegrableOn (v p) (I p)) →
    (∀ p : Z, ∀ᵐ q ∂volume.restrict (I p), w (A p q).1 * fluxPolarDensity (A p) q = v p q) →
    IntegrableOn w (fluxOmega S P d k) (surfaceMeasure E3) ∧
    (∫ y in fluxOmega S P d k, w y ∂surfaceMeasure E3) =
      svAreaFactor * ∑' p : Z, ∫ q in I p, v p q := by
  intro Z I v hi he
  refine flux_signed_area hsel hbuf ?_ v hi he
  obtain ⟨hP,hPK,_,_,_,_,hb,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  have hPS : P ⊆ S := hPK.trans inter_subset_left
  have hz : Z.Finite := hP.subset fun _ h => h.1
  let _ : Countable Z := hz.countable.to_subtype
  let X := fun p q => (A p q).1
  let M := fun p => X p '' I p
  let Y := ⋃ p ∈ Z, M p
  have hcell (p : Z) : MeasurableSet (M p) ∧
      AEMeasurable w ((surfaceMeasure E3).restrict (M p)) := by
    obtain ⟨a,b,δ,hδ,ha,hb,hab,hA,h0,hinj⟩ := (hfan p p.property).1
    have hu (θ) : X p (0,θ) = p := congrArg Prod.fst (h0 θ)
    have hpos : ‖(p : E3)‖ < 1 / 4 := mem_ball_zero_iff.mp (hK (hPK p.property.1).2)
    obtain ⟨j,_,hj,_⟩ :=
      flux_regular_jacobi hs hproper ho hpos hδ hd hd' hG hsmall hA h0 ha hb hab hGauss
    have hI : IsSigmaCompact (I p) := flux_params_sigma hs p.property.1 hk hδ hA hu
    have hl := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS p.property.1)))
      (by norm_num : (0 : ℝ) < 20)
    have hsub : I p ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π :=
      fun _ h => ⟨⟨hl.trans h.1.1.1,h.1.1.2⟩,h.1.2⟩
    have hdif (q) (hq : q ∈ I p) : DifferentiableAt ℝ (X p) q :=
      (hA.position ⟨(neg_lt_zero.mpr hδ).trans (hsub hq).1.1,hq.1.1.2⟩ q.2).1.differentiableAt
        one_ne_zero
    have hgram (q) (hq : q ∈ I p) := hj q.2 q.1 (Ioo_subset_Ico_self (hsub hq).1)
    have hin := (flux_fan_area (j := j) hs hproper ho hδ hA h0 hinj hI hsub
      (fun q hq => flux_params_distance hs hPS p.property.1 hk hδ hA hu hq) (fun q hq => by
        obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hgram q hq
        exact ⟨h₁,h₂,h₃,h₄⟩)).1
    refine ⟨(flux_image_null hs hPS p.property.1 hd hk hδ hA hu).1,
      flux_signed_image hI hdif hin ?_⟩
    have hm : MeasurableSet (I p) := by
      obtain ⟨B,hB,h⟩ := hI
      rw [← h]
      exact MeasurableSet.iUnion fun n => (hB n).measurableSet
    have hmeas : Measurable (fluxPolarDensity (A p)) :=
      (measurable_fderiv_apply_const ℝ (X p) (0,1)).norm
    refine ((hi p).aemeasurable.div hmeas.aemeasurable).congr ?_
    filter_upwards [ae_restrict_mem hm,he p] with q hq h
    obtain ⟨_,_,hj',_,hl'⟩ := hgram q hq
    have hne : fluxPolarDensity (A p) q ≠ 0 := by
      rw [real_inner_self_eq_norm_sq] at hj'
      exact (sq_pos_iff.mp (hj'.trans_gt (sq_pos_of_pos
        ((half_pos (hsub hq).1.1).trans_le hl'))))
    exact (congrArg (· / fluxPolarDensity (A p) q) h.symm).trans (mul_div_cancel_right₀ _ hne)
  have hy : MeasurableSet Y :=
    MeasurableSet.biUnion hz.countable (fun p hp => (hcell ⟨p,hp⟩).1)
  have hw : AEMeasurable w ((surfaceMeasure E3).restrict Y) := by
    unfold Y
    rw [← iUnion_subtype (fun p => p ∈ Z) (fun p => M p)]
    exact aemeasurable_iUnion_iff.mpr fun p => (hcell p).2
  refine ((aemeasurable_indicator_iff hy).mpr hw).restrict.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_fluxOmega hs hP)] with x hx
  by_cases hn : w x = 0
  · simp [Set.indicator,hn]
  refine indicator_of_mem (show x ∈ Y from ?_) _
  exact flux_cover (A := A) hP hd hk (fun y h => ⟨(hb y h).1,(hb y h).2.2.2.2⟩)
    (fun p hp => (hfan p hp).2.1) hx (hbuf x hx.1 hn)

end RemovableSingularityLean.IntrinsicFlux
