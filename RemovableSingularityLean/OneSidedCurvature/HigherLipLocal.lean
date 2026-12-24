/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLipJet
import RemovableSingularityLean.OneSidedCurvature.MassCutoff
import RemovableSingularityLean.LocalGeometry.SVApprox
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Local Lipschitz cutoffs and ambient approximants

§4. Start with relative compact support. On one oriented
window, multiply the approximants by a fixed ambient cutoff to preserve
their surface jets and ensure support inside the working open set.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter LocalGeometry RemovalCriteria
open scoped ENNReal ContDiff Topology RealInnerProductSpace Manifold

variable {S U W K : Set E3} {u : E3 → ℝ} {N : E3 → E3}

local notation "μ" => surfaceMeasure E3

private theorem jet_vanish {x : E3} (hx : x ∈ S) (hk : IsCompact K) (hn : x ∉ K)
    (hu : ∀ y ∈ S, u y ≠ 0 → y ∈ K) : (u x, gapBaseGradient S u x) = 0 := by
  apply sv_jet_zero (N := fun y => NormedSpace.normalize (gapBaseNormal S y y)) _ hx
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds hn)] with z hz hz'
  exact not_ne_iff.mp (mt (hu z hz) hz')

theorem higher_lip_local (hs : embedded_surface S) (ho : IsOpen U) (hu : S ⊆ U)
    (hw : IsOpen W) (hc : ContinuousOn N (S ∩ W))
    (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (hl : ∃ B, LipschitzOnWith B u S) (hk : IsCompact K) (hks : K ⊆ S ∩ W)
    (hz : ∀ y ∈ S, u y ≠ 0 → y ∈ K) :
    ∃ (v : ℕ → E3 → ℝ) (L : Set E3) (C : ℝ), IsCompact L ∧ L ⊆ S ∧
      (∀ n, ContDiff ℝ 1 (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ U ∧
        ∀ x ∈ S, (x ∉ L → v n x = 0) ∧ ‖(v n x, gapBaseGradient S (v n) x)‖ ≤ C) ∧
      ∀ᵐ x ∂(μ).restrict S, Tendsto (fun n => (v n x, gapBaseGradient S (v n) x))
        atTop (𝓝 (u x, gapBaseGradient S u x)) := by
  have hk' : IsCompact ((Subtype.val : (S ∩ W : Set E3) → E3) ⁻¹' K) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact hk
    · exact fun x hx => ⟨⟨x, hks hx⟩, rfl⟩
  have hsupp : HasCompactSupport ((S ∩ W : Set E3).domRestrict u) :=
    HasCompactSupport.of_support_subset_isCompact hk' fun x hx => hz x x.property.1 hx
  have hm := measurableSet_gap_surface hs
  obtain ⟨v,_,L,C,hL,hLs,hd,ht⟩ := sv_approx (hm.inter hw.measurableSet) hw
    inter_subset_right (sv_cover hs hw hc hn) hsupp (hl.imp fun _ h => h.mono inter_subset_left)
  obtain ⟨χ,_,hχ,hχc,hsub,_,hone,_⟩ := mass_cutoff hL (hw.inter ho)
    (fun _ hx => ⟨(hLs hx).2,hu (hLs hx).1⟩)
  let a := fun n => χ * v n
  have he (n) (x) (hx : x ∈ S ∩ W) : a n x = v n x := by
    by_cases h : v n x = 0
    · simp [a,h]
    · simp [a,hone _ ((hd n).2.2.2.2.1 x hx h)]
  have he' (n) (x) (hx : x ∈ S ∩ W) :
      (a n x, gapBaseGradient S (a n) x) = svJet (S ∩ W) N (v n) x := by
    rw [higher_lip_jet hs hw hx (hn x hx)]
    have heq : a n =ᶠ[𝓝[S ∩ W] x] v n := by
      filter_upwards [self_mem_nhdsWithin] with z hz using he n z hz
    simp only [svJet, gapTangentialGradient, gradientWithin, he n x hx, heq.fderivWithin_eq_of_mem hx]
  have haz (n) (x) (hx : x ∈ S) (hne : a n x ≠ 0) : x ∈ L := by
    have hc' : χ x ≠ 0 := left_ne_zero_of_mul hne
    have hxw := (hsub (subset_tsupport χ hc')).1
    exact (hd n).2.2.2.2.1 x ⟨hx,hxw⟩ (right_ne_zero_of_mul hne)
  refine ⟨a,L,max 0 C,hL,hLs.trans inter_subset_left,?_,?_⟩
  · intro n
    refine ⟨hχ.mul (hd n).1, hχc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left,
      tsupport_mul_subset_left.trans (hsub.trans inter_subset_right),?_⟩
    intro x hx
    refine ⟨fun h => not_ne_iff.mp (mt (haz n x hx) h),?_⟩
    by_cases h : x ∈ W
    · rw [he' n x ⟨hx,h⟩]
      exact ((hd n).2.2.2.2.2 x ⟨hx,h⟩).trans (le_max_right _ _)
    · rw [jet_vanish hx hL (fun h' => h (hLs h').2) (haz n),norm_zero]
      exact le_max_left _ _
  have hres : (μ).restrict (S ∩ W) = ((μ).restrict S).restrict W := by
    rw [Measure.restrict_restrict hw.measurableSet, inter_comm]
  rw [hres] at ht
  filter_upwards [ae_restrict_mem hm, (ae_restrict_iff' hw.measurableSet).mp ht] with x hx h
  by_cases hxw : x ∈ W
  · simp_rw [fun n => he' n x ⟨hx,hxw⟩, higher_lip_jet hs hw ⟨hx,hxw⟩ (hn x ⟨hx,hxw⟩)]
    exact h hxw
  · simp_rw [fun n => jet_vanish hx hL (fun h' => hxw (hLs h').2) (haz n),
      jet_vanish hx hk (fun h' => hxw (hks h').2) hz]
    exact tendsto_const_nhds

end RemovableSingularityLean.OneSidedCurvature
