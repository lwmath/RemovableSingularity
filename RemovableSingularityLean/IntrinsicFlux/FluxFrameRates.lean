/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarTrace
public import RemovableSingularityLean.IntrinsicFlux.FluxUnitNormal
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Rotation rates of the radial field

§5. The velocity along the geodesic has normal
acceleration, so its frame rotation vanishes in the radial direction.
In the transverse direction the rotation equals the surface divergence.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology

local notation "D" => fderiv ℝ

theorem flux_frame_rates {S : Set E3} {g : E3 → ℝ} {γ V : ℝ → E3} {t m : ℝ}
    {E : Fin 2 → E3 → E3} (hs : embedded_surface S) (hg : defines_surface_at 2 g S (γ t))
    (hu : MassUnitAt S γ V t) (hm : ∀ᶠ r in 𝓝 t, γ r ∈ S)
    (hr : ∀ᶠ r in 𝓝 t, E 0 (γ r) = V r)
    (hd : DifferentiableAt ℝ (E 0) (γ t)) (hdiv : fluxHasDiv S (E 0) (γ t) m)
    (he : Orthonormal ℝ (fun i => E i (γ t)))
    (ht : ∀ i, ⟪gapLocalNormal g (γ t),E i (γ t)⟫ = 0) :
    let x := γ t
    let e := fun i => E i x
    (∀ i, e i ∈ tangentConeAt ℝ S x) ∧
      ⟪D (E 0) x (e 0),e 1⟫ = 0 ∧ ⟪D (E 0) x (e 1),e 1⟫ = m := by
  intro x e
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hc (i) : e i ∈ tangentConeAt ℝ S x := by
    rw [gap_tangentConeAt_eq hu.1 hg hn (fun z => (ho z).mp),SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact ht i
  obtain ⟨_,c,hc'⟩ := flux_unit_normal hs hg hu hm
  have hv : D (E 0) x (e 0) = c • gapLocalNormal g x := by
    rw [show e 0 = V t from hr.self_of_nhds]
    exact (hd.hasFDerivAt.comp_hasDerivAt t hu.2.2.1).unique
      (hc'.congr_of_eventuallyEq hr)
  have hz (i) : ⟪D (E 0) x (e 0),e i⟫ = 0 := by
    rw [hv,real_inner_smul_left,show ⟪gapLocalNormal g x,e i⟫ = 0 from ht i,mul_zero]
  have h := hdiv.2.2.2 (E 0) hd .rfl e he hc
  rw [Fin.sum_univ_two,hz 0,zero_add] at h
  exact ⟨hc,hz 1,h⟩

end RemovableSingularityLean.IntrinsicFlux
