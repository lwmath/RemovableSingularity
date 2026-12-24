/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVJet
import RemovableSingularityLean.LocalGeometry.SVLipLimit
import RemovableSingularityLean.LocalGeometry.SVLipPullback
import RemovableSingularityLean.LocalGeometry.SVTransfer
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Lipschitz tests in the affine equation

§4. Take the two signs of the chart integral in the
Lipschitz limit. The area formula transports the combined integrand
to the surface. Compact support in the chart removes all terms outside.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

local notation "Domain" => Plane × (ℝ × (Plane →L[ℝ] ℝ))

theorem tube_aff_transfer (p : SVPatch M N) (hm : MeasurableSet M)
    (J : E3 → Jet →L[ℝ] ℝ) (hc : ContinuousOn (J ∘ p.X) (Disk p.r))
    (he : ∀ v : Plane → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ Disk p.r →
      (∫ x in Disk p.r, joArea p.X x * J (p.X x) (v x,svGrad p.X v x)) = 0)
    {k : Set E3} (hk : IsCompact k) (hks : k ⊆ M ∩ p.O)
    {u : E3 → ℝ} (hu : ∀ y ∈ M, u y ≠ 0 → y ∈ k) (hl : ∃ C, LipschitzOnWith C u M) :
    IntegrableOn (fun y => J y (svJet M N u y)) M μ ∧
      (∫ y in M, J y (svJet M N u y) ∂μ) = 0 := by
  let s := Disk p.r
  have hsub : s ⊆ Cl p.r := ball_subset_closedBall
  have hX : p.X '' s ⊆ M := p.hiso ▸ inter_subset_left
  have hku : HasCompactSupport ((M ∩ p.O).domRestrict u) := by
    have H : IsCompact ((Subtype.val : ↥(M ∩ p.O) → E3) ⁻¹' k) := by
      rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
      · exact hk
      exact fun _ hx => ⟨⟨_,hks hx⟩,rfl⟩
    exact HasCompactSupport.of_support_subset_isCompact H fun z hz => hu z z.property.1 hz
  obtain ⟨L,hL⟩ := hl
  obtain ⟨hcompact,L',hLip⟩ := sv_lipschitz_pullback p.hc (sv_patch_inj p)
    (p.hiso ▸ hku) ⟨L,hL.mono hX⟩
  let T := fun z : Domain => joArea p.X z.1 *
    J (p.X z.1) (z.2.1,∑ i, z.2.2 (b i) • joDual p.X i z.1)
  have ht : ContinuousOn T (s ×ˢ univ) := by
    have H (i) : ContinuousOn (joDual p.X i) s := by
      intro x hx
      have h := hsub hx
      exact ((jo_dual (p.hc x h) (p.hi x h) (fun j => p.ht x h (b j))).1 i).continuousAt.continuousWithinAt
    have hρ : ContinuousOn (joArea p.X) s := by
      intro x hx
      have h := hsub hx
      exact (jo_area_smooth (p.hc x h) (p.hi x h)).continuousAt.continuousWithinAt
    have hfst : MapsTo Prod.fst (s ×ˢ (univ : Set (ℝ × (Plane →L[ℝ] ℝ)))) s := fun _ h => h.1
    exact (hρ.comp continuousOn_fst hfst).mul
      ((hc.comp continuousOn_fst hfst).clm_apply (continuous_snd.fst.continuousOn.prodMk
        (continuousOn_finsetSum _ fun i _ =>
          (continuous_snd.snd.continuousOn.clm_apply continuousOn_const).smul
            ((H i).comp continuousOn_fst hfst))))
  have hz (x) (_ : x ∈ s) : T (x,0) = 0 := by
    simp only [T,Prod.fst_zero,Prod.snd_zero,zero_apply,zero_smul,Finset.sum_const_zero]
    exact mul_eq_zero_of_right _ (map_zero _)
  obtain ⟨hint,hpos⟩ := sv_lipschitz_limit isOpen_ball T ht hz hcompact ⟨L',hLip⟩
  have hneg := (sv_lipschitz_limit isOpen_ball (-T) ht.neg
    (fun x hx => by rw [Pi.neg_apply,hz x hx,neg_zero]) hcompact ⟨L',hLip⟩).2
  have hzero : (∫ x in s, T (x,(u ∘ p.X) x,D (u ∘ p.X) x)) = 0 := by
    refine le_antisymm ?_ (hpos fun v hv hv' hts => (he v hv hv' hts).ge)
    have h := hneg fun v hv hv' hts => by
      simp only [Pi.neg_apply,integral_neg]
      exact (neg_nonneg.mpr (he v hv hv' hts).le)
    simpa only [Pi.neg_apply,integral_neg,neg_nonneg] using h
  have heq : (fun x => joArea p.X x * J (p.X x) (svJet M N u (p.X x))) =ᵐ[volume.restrict s]
      fun x => T (x,(u ∘ p.X) x,D (u ∘ p.X) x) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (hLip.ae_differentiableWithinAt_of_mem («μ» := volume))] with x hx hd
    rw [sv_jet_chart p hx ((hd hx).differentiableAt (isOpen_ball.mem_nhds hx))]
    rfl
  refine sv_area_zero p hm ?_ (hint.congr heq.symm) ((integral_congr_ae heq).trans hzero)
  intro y hy hy'
  have hu' : svJet M N u y = 0 := by
    refine sv_jet_zero ?_ hy
    have h : y ∉ k := fun h => hy' (hks h).2
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hk.isClosed.isOpen_compl.mem_nhds h)] with z hz hz'
    exact not_ne_iff.mp (mt (hu z hz) hz')
  rw [hu',map_zero]

end RemovableSingularityLean.OneSidedCurvature
