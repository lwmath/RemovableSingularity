/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCTangentChart
import RemovableSingularityLean.Foundations.Flow
import RemovableSingularityLean.Foundations.PlaneVariation

/-!
# A tangent flow reparametrizes the surface

§2. A trajectory starting in the surface stays there
locally by the coordinate ODE. Relative closedness allows continuation
to the whole time interval. Negative time gives the reverse inclusion.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology
open scoped Manifold ContDiff

local notation "I₃" => 𝓘(ℝ, E3)

variable {S U : Set E3} {Y : E3 → E3} {Φ : ℝ → E3 → E3} {δ : ℝ}

/-- The flow of a C¹ field tangent along the surface preserves the
entire surface at every time in its symmetric flow interval. -/
theorem nc_tangent_image (hs : embedded_surface S) (hp : closure S ∩ U ⊆ S) (ho : IsOpen U)
    (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ U)
    (htan : ∀ x ∈ S ∩ U, ∃ f : E3 → ℝ, defines_surface_at 2 f S x ∧ fderiv ℝ f x (Y x) = 0)
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : Φ t '' S = S := by
  let I := Ioo (-δ) δ
  have hzero : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hY' := contMDiff_vectorSpace_iff_contDiff.mpr hY
  have hfix (x : E3) (hx : x ∉ U) (s : ℝ) (hs : s ∈ I) : Φ s x = x :=
    variation_flow_fixed hY' h₀ hf
      (Classical.byContradiction fun h => hx (hsub (subset_closure h))) hs
  have hmem (x : E3) (hx : x ∈ S) (s : ℝ) (hs' : s ∈ I) : Φ s x ∈ S := by
    by_cases h : x ∈ U
    · have hU (u : ℝ) (hu : u ∈ I) : Φ u x ∈ U := by
        by_contra hn
        exact hn ((variation_flow_injective hY' h₀ hf hu (hfix _ hn u hu)).symm ▸ h)
      let A := {u | Φ u x ∈ S} ∩ I
      have ha : IsOpen A := by
        apply isOpen_iff_mem_nhds.mpr
        intro u hu
        have hi := isOpen_Ioo.mem_nhds hu.2
        exact (nc_tangent_local hs ho hY htan ((hf x).isMIntegralCurveAt hi)
          ⟨hu.1,hU u hu.2⟩).and hi
      have hclosed : closure A ∩ I ⊆ A := by
        intro u hu
        have hc := ((hf x).continuousWithinAt hu.2).continuousAt (isOpen_Ioo.mem_nhds hu.2)
        have hm : MapsTo (fun v => Φ v x) A S := fun _ hv => hv.1
        have hcx : Φ u x ∈ closure S := closure_mono hm.image_subset (mem_closure_image hc hu.1)
        exact ⟨hp ⟨hcx,hU u hu.2⟩,hu.2⟩
      have h₀A : (0 : ℝ) ∈ A := ⟨show Φ 0 x ∈ S by rwa [h₀,id_eq],hzero⟩
      exact (isPreconnected_Ioo.subset_of_closure_inter_subset ha
        ⟨0,hzero,h₀A⟩ hclosed hs').1
    · rwa [hfix x h s hs']
  refine Subset.antisymm (image_subset_iff.mpr fun x hx => hmem x hx t ht) ?_
  intro x hx
  have hn : -t ∈ I := ⟨neg_lt_neg ht.2,neg_lt.mp ht.1⟩
  have he := variation_flow_leftInverse hY' h₀ hf hn x
  rw [neg_neg] at he
  exact ⟨Φ (-t) x,hmem x hx _ hn,he⟩

end RemovableSingularityLean.LocalGeometry
