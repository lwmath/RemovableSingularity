/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSignedDensity
public import RemovableSingularityLean.IntrinsicFlux.FluxPolarFormRegular
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The signed integrand in a normal chart

§5. Both angular derivatives carry the same signed
Jacobian. Cancel this coefficient before taking absolute values.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "D" => fderiv ℝ

local notation "Q" => ℝ × ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem flux_signed_identity {F : E3 → E3 → ℝ} {S : Set E3} {A : Q → E3 × E3}
    {ν : E3 → E3} {B : Data → Cov} (β : E3 × E3 → Cov) (f : E3 → ℝ) (l : ℝ)
    {G : E3 → Q} {g : E3 → ℝ} {q : Q} {J : ℝ}
    (hA : ContDiffAt ℝ 1 A q) (hG : ContDiffAt ℝ 1 G (A q).1)
    (hi : ∀ᶠ z in 𝓝 q, G (A z).1 = z) (hg : defines_surface_at 2 g S (A q).1)
    (hB : ContDiff ℝ ∞ B) (hν : ∀ᶠ z in 𝓝 q, ν (A z).1 = gapLocalNormal g (A z).1)
    (ha : ContDiffAt ℝ 1 (fun z => fluxRadialA F S (A z).1 (A z).2) q) (hJ : J ≠ 0) :
    let X := fun z => (A z).1
    let x := X q
    let N := gapLocalNormal g
    let E := fluxPolarFrame A G g
    D X q (1,0) = E 0 x → D X q (0,1) = J • E 1 x → ‖E 1 x‖ = 1 →
    fluxSignedDensity F S A ν B β f l q = f x ^ 2 * (fluxWedge B N E x +
      (deriv (fun t => fluxRadialA F S (A (t,q.2)).1 (A (t,q.2)).2) q.1 -
        β (x,N x) (D N x (E 1 x))) / (l + q.1)) := by
  intro X x N E h₀ h₁ hu
  let n := ν ∘ X
  let e := fun z => fluxOrientedFrame (n z) (A z).2
  let H := fun z => B ((X z,n z),e z)
  let a := fun z => fluxRadialA F S (X z) (A z).2
  have hn : n =ᶠ[𝓝 q] N ∘ X := hν
  have he : ∀ᶠ z in 𝓝 q, e z = fun i => E i (X z) := by
    filter_upwards [hi,hn] with z hz hw
    funext i
    change fluxOrientedFrame (n z) (A z).2 i = fluxOrientedFrame (N (X z)) (A (G (A z).1)).2 i
    rw [hz,hw]
    rfl
  have hH : H =ᶠ[𝓝 q] fluxMovingCovector B N E ∘ X := by
    filter_upwards [he,hn] with z hz hw
    dsimp only [H]
    rw [hz,hw]
    rfl
  have ht : HasDerivAt (fun t : ℝ => (t,q.2)) (1,0) q.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hd : D a q (1,0) = deriv (fun t => a (t,q.2)) q.1 :=
    ((ha.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq q.1 ht rfl).deriv.symm
  have hv : ⟪D X q (0,1),e q 1⟫ = J := by
    rw [h₁,congrFun he.self_of_nhds 1,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,
      one_pow,mul_one]
  have hreg := (flux_polar_form_regular hA hG hi.self_of_nhds hg hB).1
  have hN := (gap_local_normal_eventually hg).self_of_nhds.1
  have hX : DifferentiableAt ℝ X q := hA.fst.differentiableAt one_ne_zero
  have dN : D n q = (D N x).comp (D X q) := hn.fderiv_eq.trans
    (fderiv_comp q (hN.differentiableAt one_ne_zero) hX)
  have dH : D H q = (D (fluxMovingCovector B N E) x).comp (D X q) := hH.fderiv_eq.trans
    (fderiv_comp q (hreg.differentiableAt one_ne_zero) hX)
  change f x ^ 2 * ((D H q (1,0) (D n q (0,1)) - D H q (0,1) (D n q (1,0))) /
    ⟪D X q (0,1),e q 1⟫ + (D a q (1,0) - β (x,n q) (D n q (0,1)) /
      ⟪D X q (0,1),e q 1⟫) / (l + q.1)) = _
  rw [hv,hd,dH,dN,show n q = N x from hn.self_of_nhds]
  simp only [ContinuousLinearMap.comp_apply,h₀,h₁,map_smul,smul_apply,
    smul_eq_mul,← mul_sub,mul_div_cancel_left₀ _ hJ]
  rfl

end RemovableSingularityLean.IntrinsicFlux
