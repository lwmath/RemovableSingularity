/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassCutoff
public import RemovableSingularityLean.RemovalCriteria.SlideDisksEnergy
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Topology.Compactness.Compact

/-!
# Variation tests across the lower face

§4. Cut off the ambient vector field near the
compact part of the surface in the closed energy window. The actual
flow agrees for short time on the entire surface. Only the time of
agreement and the auxiliary cutoff depend on its distance to the face.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology RemovalCriteria
open scoped Manifold ContDiff

local notation "I₃" => 𝓘(ℝ, E3)

variable {S U V : Set E3} {F : E3 → E3 → ℝ}

theorem weight_variation {test : (ℝ → ℝ) → Prop} (hp : proper_in S U)
    (hv : IsOpen V) (hs : S ⊆ V) (h : variation_test (N := E3) F S V test) :
    variation_test (N := E3) F S U test := by
  intro X hx W ho hk hw hsub
  let Z : E3 → E3 := X
  have hc : ContDiff ℝ 1 Z := contMDiff_vectorSpace_iff_contDiff.mp hx
  have ht : tsupport Z ⊆ W := hsub
  have hz : HasCompactSupport Z :=
    hk.of_isClosed_subset (isClosed_tsupport Z) (ht.trans subset_closure)
  let K := S ∩ closure W
  have hK : IsCompact K := hp.isCompact_inter hk hw
  obtain ⟨A,ha,hka,hav,hac⟩ := exists_open_between_and_isCompact_closure hK hv
    (inter_subset_left.trans hs)
  obtain ⟨L,hL,hkl,hla⟩ := exists_compact_between hK ha hka
  obtain ⟨χ,_,hχ,_,hχa,_,hχL,_⟩ := mass_cutoff hL ha hla
  let Y : E3 → E3 := χ • Z
  have hy : ContDiff ℝ 1 Y := hχ.smul hc
  have hy' := contMDiff_vectorSpace_iff_contDiff.mpr hy
  have hyt : tsupport Y ⊆ W ∩ A := subset_inter
    ((tsupport_smul_subset_right χ Z).trans ht) ((tsupport_smul_subset_left χ Z).trans hχa)
  have hcl := closure_mono (inter_subset_right (s := W) (t := A))
  obtain ⟨δ,Ψ,e,hδ,hψ,hg,he,htest⟩ := h Y hy' (W ∩ A) (ho.inter ha)
    (hac.of_isClosed_subset isClosed_closure hcl) (hcl.trans hav) hyt
  obtain ⟨Φ,hφ,hf,_⟩ := exists_complete_compact_field_flow hc hz
  have hj := euclideanFlowRegularity_of_contDiff hc hz δ Φ hδ hφ
    (fun x => (hf x).isMIntegralCurveOn _)
  have hmem : ({0} : Set ℝ) ×ˢ K ⊆ interior (Function.uncurry Φ ⁻¹' interior L) := by
    rintro ⟨t,x⟩ ⟨ht₀,hxk⟩
    change t = 0 at ht₀
    subst t
    have hc' := hj.continuousOn.continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show ((0 : ℝ),x) ∈ Ioo (-δ) δ ×ˢ univ from ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,mem_univ _⟩))
    exact mem_interior_iff_mem_nhds.mpr
      (hc'.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa [Function.uncurry,hφ] using hkl hxk)))
  obtain ⟨P,Q,hP,_,h₀,hQ,hPQ⟩ := generalized_tube_lemma isCompact_singleton hK
    isOpen_interior hmem
  obtain ⟨r,hr,hrP⟩ := Metric.mem_nhds_iff.mp
    ((hP.inter isOpen_Ioo).mem_nhds (show (0 : ℝ) ∈ P ∩ Ioo (-δ) δ from
      ⟨h₀ rfl,neg_lt_zero.mpr hδ,hδ⟩))
  have hi : Ioo (-r) r ⊆ P ∩ Ioo (-δ) δ := by
    simpa [Real.ball_eq_Ioo] using hrP
  have hsI := hi.trans inter_subset_right
  have heq (t) (ht' : t ∈ Ioo (-r) r) : EqOn (Φ t) (Ψ t) S := by
    intro x hxs
    have hcurve : IsMIntegralCurveOn (I := I₃) (fun u => Φ u x) Y (Ioo (-r) r) := by
      intro u hu
      have hZY : Y (Φ u x) = Z (Φ u x) := by
        by_cases hxw : x ∈ closure W
        · have hm := interior_subset (hPQ (show (u,x) ∈ P ×ˢ Q from
            ⟨(hi hu).1,hQ ⟨hxs,hxw⟩⟩))
          simp [Y,hχL (Φ u x) (interior_subset hm)]
        have hzero : Z x = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hxw (subset_closure (ht h)))
        have hfix := variation_flow_fixed hx hφ
          (fun y => (hf y).isMIntegralCurveOn (Ioo (-r) r)) hzero hu
        simp [hfix,Y,hzero]
      rw [hZY]
      exact (hf x).isMIntegralCurveOn (Ioo (-r) r) u hu
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr,hr⟩) hy' hcurve
      ((hg x).mono hsI) (show Φ 0 x = Ψ 0 x by rw [hφ,hψ]) ht'
  refine ⟨r,Φ,e,hr,hφ,fun x => (hf x).isMIntegralCurveOn _,?_,htest⟩
  intro t ht'
  rw [Set.image_congr (heq t ht')]
  have hsw : S ∩ W = S ∩ (W ∩ A) := by
    exact Subset.antisymm (fun x hx' => ⟨hx'.1,hx'.2,hka ⟨hx'.1,subset_closure hx'.2⟩⟩)
      (fun x hx' => ⟨hx'.1,hx'.2.1⟩)
  have hw' : Ψ t '' S ∩ W = Ψ t '' S ∩ (W ∩ A) := by
    rw [variation_flow_inter hy' hψ hg (hyt.trans inter_subset_left) (hsI ht'),
      variation_flow_inter hy' hψ hg hyt (hsI ht'),hsw]
  have H := he t (hsI ht')
  unfold has_energy at H ⊢
  rwa [hw']

/-- The tube may cross the lower graph. No uniform separation of the
surface from that graph is required. -/
theorem weight_lower_face {h : E3 → ℝ} (ho : IsOpen U) (hc : ContinuousOn h U)
    (hp : proper_in S (U ∩ {x | 0 < h x}))
    (hmiss : ∀ x ∈ closure S ∩ U, h x ≠ 0)
    (hstat : stationary F S (U ∩ {x | 0 < h x}))
    (hstable : stable F S (U ∩ {x | 0 < h x})) :
    proper_in S U ∧ stationary F S U ∧ stable F S U := by
  have hv : IsOpen (U ∩ {x | 0 < h x}) := hc.isOpen_inter_preimage ho isOpen_Ioi
  have hs : S ⊆ U := hp.1.trans inter_subset_left
  have hpr : proper_in S U := by
    refine ⟨hs,?_⟩
    intro x hx
    have hl : 0 ≤ h x := ContinuousWithinAt.closure_le hx.1 continuousWithinAt_const
      ((hc x hx.2).mono hs) (fun y hy => (show 0 < h y from (hp.1 hy).2).le)
    exact hp.2 ⟨hx.1,hx.2,lt_of_le_of_ne hl (hmiss x hx).symm⟩
  exact ⟨hpr,weight_variation hpr hv hp.1 hstat,weight_variation hpr hv hp.1 hstable⟩

end RemovableSingularityLean.OneSidedCurvature
