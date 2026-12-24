/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlOrientation
public import RemovableSingularityLean.OneSidedCurvature.HigherDivUnique
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The absolute curl on an overlap

§7. Split an overlap into the open regions where two
continuous local normals cannot be opposite and cannot coincide.
The two tests determine the same absolute density there.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

variable {S O : Set E3} {n m V : E3 → E3} {f g : E3 → ℝ}

private theorem band_curl_test_neg (h : higherLocalTest S O 1 g 0 (bandCurlFlux m V) 0) :
    higherLocalTest S O 1 (-g) 0 (bandCurlFlux (-m) V) 0 := by
  intro ψ hψ ht
  obtain ⟨hi,hz⟩ := h ψ hψ ht
  have he : higherTestDensity S 1 (-g) 0 (bandCurlFlux (-m) V) 0 ψ =
      -(higherTestDensity S 1 g 0 (bandCurlFlux m V) 0 ψ) := by
    funext x
    simp only [higherTestDensity,Pi.neg_apply,bandCurlFlux,Real.rpow_zero,one_mul,
      zero_mul,zero_smul,zero_add,← tubeCrossL_apply,map_neg,neg_apply,neg_neg,
      inner_neg_left,mul_neg,neg_add]
  rw [he]
  refine ⟨hi.neg,?_⟩
  simp only [Pi.neg_apply,integral_neg,hz,neg_zero]

theorem band_curl_overlap (hs : embedded_surface S) (ho : IsOpen O)
    (hn : ∀ x ∈ S ∩ O, ContDiffAt ℝ 1 n x ∧
      (gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x))
    (hm : ∀ x ∈ S ∩ O, ContDiffAt ℝ 1 m x ∧
      (gapBaseNormal S x x = m x ∨ gapBaseNormal S x x = -m x))
    (hf : IntegrableOn f (S ∩ O) μ) (hg : IntegrableOn g (S ∩ O) μ)
    (ht : higherLocalTest S O 1 f 0 (bandCurlFlux n V) 0)
    (ht' : higherLocalTest S O 1 g 0 (bandCurlFlux m V) 0) :
    ∀ᵐ x ∂(μ).restrict (S ∩ O), |f x| = |g x| := by
  let A := O ∩ interior {x | n x ≠ -m x}
  let B := O ∩ interior {x | n x ≠ m x}
  have ha : IsOpen A := ho.inter isOpen_interior
  have hb : IsOpen B := ho.inter isOpen_interior
  have he (x) (hx : x ∈ S ∩ O) : n x = m x ∨ n x = -m x := by
    have h := (hm x hx).2
    rcases (hn x hx).2 with e|e
    · rwa [e] at h
    rw [e] at h
    exact h.elim (fun h => Or.inr (neg_eq_iff_eq_neg.mp h)) (fun h => Or.inl (neg_inj.mp h))
  have hu : S ∩ O ⊆ (S ∩ A) ∪ (S ∩ B) := by
    intro x hx
    have hc := (hn x hx).1.continuousAt
    have hc' := (hm x hx).1.continuousAt
    by_cases h : n x = m x
    · have hne : n x ≠ -m x := by
        intro h'
        have e := congrArg (inner ℝ (m x)) (h.symm.trans h')
        have hnorm : ‖m x‖ = 1 := by
          rcases (hm x hx).2 with h₀|h₀ <;>
            simpa only [h₀,norm_neg] using norm_gapBaseNormal hs hx.1
        rw [inner_neg_right,real_inner_self_eq_norm_sq,hnorm] at e
        norm_num at e
      refine Or.inl ⟨hx.1,hx.2,mem_interior_iff_mem_nhds.mpr ?_⟩
      exact ((hc.sub hc'.neg).tendsto.eventually_ne (sub_ne_zero.mpr hne)).mono
        fun _ h => sub_ne_zero.mp h
    refine Or.inr ⟨hx.1,hx.2,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact ((hc.sub hc').tendsto.eventually_ne (sub_ne_zero.mpr h)).mono
      fun _ h => sub_ne_zero.mp h
  have hA : S ∩ A ⊆ S ∩ O := fun _ h => ⟨h.1,h.2.1⟩
  have hB : S ∩ B ⊆ S ∩ O := fun _ h => ⟨h.1,h.2.1⟩
  apply ae_restrict_of_ae_restrict_of_subset hu
  rw [ae_restrict_union_iff]
  constructor
  · have H := higher_div_unique ha (hf.mono_set hA) (hg.mono_set hA)
      (ht.mono inter_subset_left) (ht'.mono inter_subset_left)
    apply Eventually.mono (H ?_) (fun _ hx => congrArg abs hx)
    filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).inter ha.measurableSet)] with x hx
    have e := (he x (hA hx)).resolve_right (interior_subset hx.2.2)
    rw [bandCurlFlux,bandCurlFlux,e]
  have H := higher_div_unique hb (hf.mono_set hB) (hg.neg.mono_set hB)
    (ht.mono inter_subset_left) ((band_curl_test_neg ht').mono inter_subset_left)
  apply Eventually.mono (H ?_) (fun _ hx => (congrArg abs hx).trans (abs_neg _))
  filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).inter hb.measurableSet)] with x hx
  have e := (he x (hB hx)).resolve_left (interior_subset hx.2.2)
  rw [bandCurlFlux,bandCurlFlux,Pi.neg_apply,e]

end RemovableSingularityLean.Weights
