/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
public import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.OneSidedCurvature.MassCutoff
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Local integrability of the actual flux

On a compact set test the divergence with the three coordinates
times a cutoff. The normal component is killed by the vertical
Hessian. The resulting three integrable pairings are exactly the
coordinates of the flux.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)})

theorem band_moment_flux_local {S O : Set E3} {F : E3 → E3 → ℝ} {V : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀) (ho : IsOpen O) (hu : O ⊆ P₀)
    (hF : ∀ x ∈ S, ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x))
    (hh : ∀ x ∈ S, ∀ z (t : ℝ), F x (t • z) = |t| * F x z) :
    let Y := fun x => fluxIntrinsicTensor F S x (V x)
    (∀ w : E3 → ℝ, ContDiff ℝ 1 w → IsCompact (S ∩ tsupport w) → S ∩ tsupport w ⊆ S ∩ O →
      IntegrableOn (fun x => ⟪Y x,gapBaseGradient S w x⟫) S μ) →
    ∀ K ⊆ S ∩ O, IsCompact K → IntegrableOn Y K μ := by
  intro Y h K hk hc
  obtain ⟨A,ha,hkA,hA⟩ := exists_compact_between hc ho (hk.trans inter_subset_right)
  obtain ⟨χ,_,hχ,hχ',hχO,_,hone,_⟩ := mass_cutoff ha ho hA
  apply integrable_piLp_iff.mpr
  intro i
  let e := EuclideanSpace.basisFun (Fin 3) ℝ i
  let f : E3 →L[ℝ] ℝ := toDual ℝ E3 e
  let w := χ * (f : E3 → ℝ)
  have hw : ContDiff ℝ 1 w := hχ.mul f.contDiff
  have ht : tsupport w ⊆ tsupport χ := tsupport_mul_subset_left
  have hcomp := hp.isCompact_inter (hχ'.isCompact.of_isClosed_subset (isClosed_tsupport w) ht)
    (ht.trans (hχO.trans hu))
  have hi := h w hw hcomp (inter_subset_inter (Subset.refl _) (ht.trans hχO))
  refine (hi.mono_set (hk.trans inter_subset_left)).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  have hxS := (hk hx).1
  obtain ⟨g,hg,hν⟩ := exists_tangent_equation hs hxS
  have hw' : w =ᶠ[𝓝 x] f := by
    filter_upwards [(show A ∈ 𝓝 x from mem_interior_iff_mem_nhds.mp (hkA hx))] with z hz
    simp [w,hone z hz]
  have hgrad : gradient w x = e := by
    rw [gradient,hw'.fderiv_eq,f.fderiv]
    exact (toDual ℝ E3).symm_apply_apply e
  have hn : ⟪Y x,gapBaseNormal S x x⟫ = 0 := by
    unfold Y fluxIntrinsicTensor fluxTensor
    rw [toDual_symm_apply]
    exact (joP_radial (hF x hxS) (hh x hxS) _).2
  rw [higher_gradient_local hs hxS hg (hw.differentiable one_ne_zero _),hgrad,← hν,
    inner_sub_right,real_inner_smul_right,hn,mul_zero,sub_zero]
  exact EuclideanSpace.inner_basisFun_real (Fin 3) (Y x) i

end RemovableSingularityLean.Weights