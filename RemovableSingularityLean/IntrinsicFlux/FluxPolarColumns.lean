/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarWedge
import RemovableSingularityLean.IntrinsicFlux.FluxUnitNormal
import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Differential of the polar parametrization

The radial column is the unit velocity. The angular column is tangent
to the surface and orthogonal to the velocity, so its coefficient in
the oriented frame has absolute value equal to the Jacobi length.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ

/-- Polar position in Euclidean coordinates centered at the parameter q. -/
@[expose] noncomputable def fluxPolarParam (A : Q → E3 × E3) (q : Q) (u : Plane) : E3 :=
  (A (q.1 + u 0,q.2 + u 1)).1

theorem flux_polar_shift {A : Q → E3 × E3} (q : Q) (u : Plane) :
    let p : Q := (q.1 + u 0,q.2 + u 1)
    let L := D (fun y => (A y).1) p
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    ContDiffAt ℝ 1 (fun y => (A y).1) p →
    ContDiffAt ℝ 1 (fluxPolarParam A q) u ∧
      D (fluxPolarParam A q) u (b 0) = L (1,0) ∧ D (fluxPolarParam A q) u (b 1) = L (0,1) := by
  intro p L b hc
  let R : Plane →L[ℝ] Q := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  have hr : HasFDerivAt (fun z => q + R z) R u := R.hasFDerivAt.const_add q
  have hd : HasFDerivAt (fluxPolarParam A q) (L.comp R) u :=
    (hc.differentiableAt one_ne_zero).hasFDerivAt.comp u (f := fun z => q + R z) hr
  refine ⟨hc.comp u (f := fun z => q + R z) (contDiffAt_const.add R.contDiff.contDiffAt),?_⟩
  rw [hd.fderiv]
  have h₀ : R (b 0) = (1,0) := by
    change (b 0 0,b 0 1) = ((1,0) : Q)
    simp [b,EuclideanSpace.basisFun_apply]
  have h₁ : R (b 1) = (0,1) := by
    change (b 1 0,b 1 1) = ((0,1) : Q)
    simp [b,EuclideanSpace.basisFun_apply]
  simp only [ContinuousLinearMap.comp_apply,h₀,h₁,and_self]

theorem flux_polar_columns {S : Set E3} {I : Set ℝ} {A : Q → E3 × E3}
    {G : E3 → Q} {g : E3 → ℝ} {J₀ : ℝ} (hs : embedded_surface S)
    (hA : MassFlowOn S A I) (ho : IsOpen I) (q : Q) (u : Plane) (hJ : 0 < J₀) :
    let p : Q := (q.1 + u 0,q.2 + u 1)
    let x := (A p).1
    let L := D (fun y => (A y).1) p
    let E := fluxPolarFrame A G g
    let J := ⟪L (0,1),E 1 x⟫
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    p.1 ∈ I → G x = p → defines_surface_at 2 g S x →
    ⟪L (1,0),L (0,1)⟫ = 0 → ⟪L (0,1),L (0,1)⟫ = J₀ ^ 2 →
    ContDiffAt ℝ 1 (fluxPolarParam A q) u ∧ D (fluxPolarParam A q) u (b 0) = E 0 x ∧
      D (fluxPolarParam A q) u (b 1) = J • E 1 x ∧ |J| = J₀ := by
  intro p x L E J b hp hG hg h₁ h₂
  obtain ⟨hu,hc⟩ := hA p.1 hp p.2
  obtain ⟨hd,hb₀,hb₁⟩ := flux_polar_shift (A := A) q u hc.fst
  have hL : HasFDerivAt (fun y => (A y).1) L p :=
    (hc.fst.differentiableAt one_ne_zero).hasFDerivAt
  have hr : HasDerivAt (fun r : ℝ => (r,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hθ : HasDerivAt (fun θ : ℝ => (p.1,θ)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hv : L (1,0) = (A p).2 :=
    (hL.comp_hasDerivAt_of_eq p.1 hr rfl).unique hu.2.2.1
  have hW : MassTangent S x (L (0,1)) :=
    ⟨_,p.2,rfl,hL.comp_hasDerivAt_of_eq p.2 hθ rfl,
      Eventually.of_forall (fun θ => (hA p.1 hp θ).1.1)⟩
  obtain ⟨_,hn,_,hk⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hw := flux_tangent hs hW
  rw [gap_tangentConeAt_eq hu.1 hg hn (fun z => (hk z).mp),SetLike.mem_coe,
    Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
  have hm : ∀ᶠ r in 𝓝 p.1, (A (r,p.2)).1 ∈ S :=
    (ho.eventually_mem hp).mono fun r hr => (hA r hr p.2).1.1
  have he : (fun i => E i x) = fluxOrientedFrame (gapLocalNormal g x) (A p).2 := by
    funext i
    change fluxOrientedFrame _ (A (G x)).2 i = _
    rw [hG]
  have h₀ : L (1,0) = E 0 x := hv.trans (congrFun he 0).symm
  have hframe := flux_oriented_frame hn hu.2.1 (flux_unit_normal hs hg hu hm).1
  rw [← he] at hframe
  have hcol : L (0,1) = J • E 1 x := by
    have hex := jo_tangent_expansion hn hframe.1 hframe.2 hw
    rw [Fin.sum_univ_two] at hex
    change ⟪L (0,1),E 0 x⟫ • E 0 x + J • E 1 x = L (0,1) at hex
    rw [← h₀,real_inner_comm,h₁,zero_smul,zero_add] at hex
    exact hex.symm
  refine ⟨hd,hb₀.trans h₀,hb₁.trans hcol,?_⟩
  apply (sq_eq_sq₀ (abs_nonneg _) hJ.le).mp
  rw [sq_abs,← h₂,hcol,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hframe.1.1 1,one_pow,mul_one,sq]

end RemovableSingularityLean.IntrinsicFlux
