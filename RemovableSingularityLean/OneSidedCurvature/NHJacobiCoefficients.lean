/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVWeightedProduct
public import RemovableSingularityLean.LocalGeometry.LogGapNormal
public import RemovableSingularityLean.LocalGeometry.LogGapAmbientDensity
public import RemovableSingularityLean.LocalGeometry.LogGapChart
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FinCases
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame

/-!
# The bilinear coefficients at the zero normal jet

§2. The pure gradient term is the vertical Hessian. The
mixed coefficient has the sign opposite to the two variation fluxes.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "V" => ℝ × E3
local notation "W" => E3 × E3

private theorem nh_polarize {A : V →L[ℝ] V →L[ℝ] ℝ} {P : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hs : ∀ a b, A a b = A b a) (hp : ∀ u v, P u v = P v u)
    (he : ∀ v, A (0,v) (0,v) = P v v) (u v : E3) : A (0,u) (0,v) = P u v := by
  have h := he (u+v)
  rw [show ((0 : ℝ),u+v) = (0,u) + (0,v) by simp] at h
  simp only [map_add,add_apply,he,hs (0,v) (0,u),hp v u] at h
  linarith only [h]

/-- At height zero the scalar block contains twice the determinant
of the shape operator. The two mixed blocks are equal. -/
theorem nh_jet_hessian {F : E3 → E3 → ℝ} {x n : E3}
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ (v : E3) (t : ℝ), F x (t • v) = |t| * F x v)
    (A : E3 →L[ℝ] E3) (f : Fin 2 → E3) (u v : ℝ) (g p : E3) :
    let H := ∑ i, ⟪f i,A (f i)⟫
    let K := H ^ 2 - ∑ i, ‖A (f i)‖ ^ 2
    let J := Function.uncurry F
    let R := H • ContinuousLinearMap.id ℝ E3 - A
    let L := J ∘ gapJet x n (LinearIsometry.id) R H (K/2)
    D (D L) 0 (u,g) (v,p) = joP F (x,n) g p -
      (u * svCorrection F (x,n) A f p + v * svCorrection F (x,n) A f g) +
      u*v * (D (D J) (x,n) (n,0) (n,0) + 2*H*svC F (x,n) n + K*svB F (x,n) n) := by
  intro H K J R L
  let Z := gapJet x n (LinearIsometry.id) R H (K/2)
  have he : Z 0 = (x,n) := by simp [Z,gapJet]
  have hJ : ContDiffAt ℝ 2 J (x,n) := hg.of_le (by decide)
  have hZ : ContDiffAt ℝ 2 Z 0 := (contDiff_gapJet ..).contDiffAt
  have hJ' : ContDiffAt ℝ 2 J (Z 0) := he.symm ▸ hJ
  have hL : ContDiffAt ℝ 2 L 0 := hJ'.comp 0 hZ
  have hs : ∀ a b, D (D L) 0 a b = D (D L) 0 b a :=
    hL.isSymmSndFDerivAt (by norm_num)
  have hp (a b) : joP F (x,n) a b = D (D J) (x,n) (0,a) (0,b) :=
    chart_vertical_hessian hJ a b
  have hr (a) : D (D J) (x,n) (0,n) (0,a) = 0 :=
    (hp n a).symm.trans (joP_radial hg hh a).1
  have hz (a b) : D (D L) 0 a b =
      D (D J) (x,n) (D Z 0 a) (D Z 0 b) + D J (x,n) (D (D Z) 0 a b) := by
    have h := fderiv_fderiv_comp_apply hJ' hZ a b
    rw [he] at h
    exact h
  have hξ (a) : D Z 0 (0,a) = -(0,a) := by
    unfold Z
    rw [fderiv_gapJet_xi]
    simp
  have ht : D Z 0 (1,0) = (n,0) + H • ((0 : E3),n) := by
    unfold Z
    rw [fderiv_gapJet_z]
    simp
  have hdiag (a) : D (D L) 0 (0,a) (0,a) = joP F (x,n) a a := by
    rw [hz,hξ,hp,map_neg,map_neg,neg_apply,neg_neg]
    unfold Z
    rw [fderiv_fderiv_gapJet_xi_xi,map_zero,add_zero]
  have hpp (a b) : joP F (x,n) a b = joP F (x,n) b a := by
    rw [hp,hp]
    exact hJ.isSymmSndFDerivAt (by norm_num) _ _
  have hmix (a) : D (D L) 0 (1,0) (0,a) = -svCorrection F (x,n) A f a := by
    rw [hz,ht,hξ]
    have hza : D (D Z) 0 (1,0) (0,a) = -(0,R a) := by
      unfold Z
      rw [fderiv_fderiv_gapJet_z_xi]
      simp
    rw [hza]
    change _ = -(D (D J) (x,n) (n,0) (0,a) + D J (x,n) (0,R a))
    simp only [map_add,map_smul,map_neg,add_apply,smul_apply,smul_eq_mul,hr]
    ring
  have hzz : D (D L) 0 (1,0) (1,0) =
      D (D J) (x,n) (n,0) (n,0) + 2*H*svC F (x,n) n + K*svB F (x,n) n := by
    rw [hz,ht]
    have hza : D (D Z) 0 (1,0) (1,0) = K • ((0 : E3),n) := by
      unfold Z
      rw [fderiv_fderiv_gapJet_z_z]
      simp [mul_div_cancel₀]
    rw [hza]
    change _ = D (D J) (x,n) (n,0) (n,0) + 2*H*D (D J) (x,n) (n,0) (0,n) +
      K*D J (x,n) (0,n)
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hr]
    rw [hJ.isSymmSndFDerivAt (by norm_num) (0,n) (n,0)]
    ring
  have split (t : ℝ) (a : E3) : (t,a) = (0,a) + t • ((1 : ℝ),(0 : E3)) := by
    ext1 <;> simp
  rw [split u g,split v p]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    nh_polarize hs hpp hdiag,hs (0,g) (1,0),hmix,hzz]
  ring

end RemovableSingularityLean.OneSidedCurvature

/-!
## Restriction of the ambient Hessian to a moving frame

§2. The ambient shape is symmetric and vanishes on the
normal. This identifies the determinant and cofactor in the two
expressions for the normal graph density.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {n : E3} {f : Fin 2 → E3} {A : E3 →L[ℝ] E3}

private theorem nh_frame_trace (hn : ‖n‖ = 1) (hf : Orthonormal ℝ f)
    (ht : ∀ i, ⟪n,f i⟫ = 0) (T : E3 →ₗ[ℝ] E3) (hz : T n = 0) :
    LinearMap.trace ℝ E3 T = ∑ i, ⟪f i,T (f i)⟫ := by
  let a : Fin 3 → E3 := ![f 0,f 1,n]
  have hu (i) : ⟪f i,n⟫ = 0 := (real_inner_comm n _).trans (ht i)
  have ho : Orthonormal ℝ a := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [a,orthonormal_iff_ite.mp hf,ht,hu,hn,hf.1]
  let b := OrthonormalBasis.mk ho
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  rw [T.trace_eq_sum_inner b,Fin.sum_univ_three,Fin.sum_univ_two]
  simp only [b,OrthonormalBasis.coe_mk]
  change ⟪f 0,T (f 0)⟫ + ⟪f 1,T (f 1)⟫ + ⟪n,T n⟫ = _
  rw [hz,inner_zero_right,add_zero]

private theorem nh_area_polynomial (hn : ‖n‖ = 1) (hf : Orthonormal ℝ f)
    (ht : ∀ i, ⟪n,f i⟫ = 0) (ha : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫) (hz : A n = 0)
    (G : E3 × E3 → ℝ) (x : E3) :
    let H := ∑ i, ⟪f i,A (f i)⟫
    let K := H ^ 2 - ∑ i, ‖A (f i)‖ ^ 2
    let R := H • ContinuousLinearMap.id ℝ E3 - A
    gapAmbientDensity G x n A.toLinearMap =
      G ∘ gapJet x n LinearIsometry.id R H (K/2) := by
  intro H K R
  let T := A.toLinearMap
  have ht₁ : LinearMap.trace ℝ E3 T = H := nh_frame_trace hn hf ht T hz
  have ht₂ : LinearMap.trace ℝ E3 (T ∘ₗ T) = ∑ i, ‖A (f i)‖ ^ 2 := by
    rw [nh_frame_trace hn hf ht _ (by change A (A n) = 0; rw [hz,map_zero])]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪f i,A (A (f i))⟫ = _
    rw [← ha,real_inner_self_eq_norm_sq]
  have hadj (v) : T.adjoint v = A v := by
    apply ext_inner_right ℝ
    intro w
    rw [LinearMap.adjoint_inner_left]
    exact (ha _ _).symm
  funext p
  change gapAmbientDensity G x n T p = _
  unfold gapAmbientDensity
  dsimp only
  rw [ht₁,ht₂,hadj]
  rfl

/-- The basis used for the Jacobi potential can be chosen independently
of the basis used to write the graph density. -/
theorem nh_frame_hessian {F : E3 → E3 → ℝ} {x : E3}
    {i : E →ₗᵢ[ℝ] E3} {B : Shape}
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ (v : E3) (t : ℝ), F x (t • v) = |t| * F x v)
    (hn : ‖n‖ = 1) (hf : Orthonormal ℝ f)
    (ht : ∀ j, ⟪n,f j⟫ = 0) (ha : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫) (hz : A n = 0)
    (hi : ∀ v, ⟪n,i v⟫ = 0)
    (hd : ∀ v, A (i v) = i (B.toEuclideanLin v)) (u v : ℝ) (g p : E) :
    let H := ∑ j, ⟪f j,A (f j)⟫
    let K := H ^ 2 - ∑ j, ‖A (f j)‖ ^ 2
    let J := Function.uncurry F
    let L := fun q : ℝ × E => J
      (x + q.1 • n, (1 + q.1 • B).det • n - i (gapFrameCofactor (1 + q.1 • B) q.2))
    D (D L) 0 (u,g) (v,p) = joP F (x,n) (i g) (i p) -
      (u * svCorrection F (x,n) A f (i p) + v * svCorrection F (x,n) A f (i g)) +
      u*v * (D (D J) (x,n) (n,0) (n,0) + 2*H*svC F (x,n) n + K*svB F (x,n) n) := by
  intro H K J L
  let R := H • ContinuousLinearMap.id ℝ E3 - A
  let Z := gapJet x n LinearIsometry.id R H (K/2)
  let M := (ContinuousLinearMap.id ℝ ℝ).prodMap i.toContinuousLinearMap
  have he : L = (J ∘ Z) ∘ M := by
    have hz' : gapAmbientDensity J x n A.toLinearMap = J ∘ Z :=
      nh_area_polynomial hn hf ht ha hz J x
    rw [← hz']
    funext q
    exact (gapAmbientDensity_frame («D» := A.toLinearMap) J x hn hi hz hd q.1 q.2).symm
  have hJ : ContDiffAt ℝ 2 (J ∘ Z) (M 0) := by
    rw [map_zero]
    have hj : ContDiffAt ℝ 2 J (Z 0) := by
      rw [show Z 0 = (x,n) by simp [Z,gapJet]]
      exact hg.of_le (by decide)
    exact hj.comp 0 (contDiff_gapJet ..).contDiffAt
  have hdM : D M = fun _ => M := funext fun _ => M.hasFDerivAt.fderiv
  rw [he,fderiv_fderiv_comp_apply hJ M.contDiff.contDiffAt,map_zero,hdM,fderiv_fun_const]
  change D (D (J ∘ Z)) 0 (u,i g) (v,i p) + D (J ∘ Z) 0 0 = _
  rw [map_zero,add_zero]
  exact nh_jet_hessian hg hh A f u v (i g) (i p)

end RemovableSingularityLean.OneSidedCurvature

/-!
## Cancellation in the polarized normal variation

§2. Use the localized second variation with unit normal
speed and weight equal to the product of height and test. Both
arguments may be C¹ only on the patch.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {F : E3 → E3 → ℝ} {X N : E → E3} {x : E} {h ψ : E → ℝ}
  {i : E →ₗᵢ[ℝ] E3} {e : E ≃L[ℝ] E} {A : E3 →L[ℝ] E3}
  {B : Shape} {f : Fin 2 → E3}

local notation "Z" => (fun y => (X y,N y))

private theorem nh_raised_grad
    (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x)) (hn : ‖N x‖ = 1)
    (ht : ∀ j, ⟪N x,D X x (b j)⟫ = 0)
    (hp : ∀ v, ⟪N x,i v⟫ = 0)
    (hd : HasFDerivAt X (i.toContinuousLinearMap.comp e.toContinuousLinearMap) x)
    (u : E → ℝ) :
    i (gapRaise e.symm (D u x)) = svGrad X u x := by
  obtain ⟨_,hy,he⟩ := jo_dual hc hi ht
  have he' (j k) : ⟪D X x (b j),joDual X k x⟫ = if j = k then 1 else 0 := by
    rw [real_inner_comm,he]
    simp only [eq_comm (a := k)]
  let v := i (gapRaise e.symm (D u x))
  have hv := jo_dual_expand hn hy ht he' v
  have hz : ⟪N x,v⟫ = 0 := hp _
  rw [hz,zero_smul,sub_zero] at hv
  refine hv.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [real_inner_comm,hd.fderiv]
  change ⟪i (gapRaise e.symm (D u x)),i (e (b j))⟫ • joDual X j x = _
  rw [i.inner_map_map,inner_gapRaise,ContinuousLinearEquiv.symm_apply_apply]

private theorem nh_weighted_flux
    (hc : ContDiffAt ℝ 2 X x) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ j, ⟪N y,D X y (b j)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hT : ∀ j, A (D X x (b j)) = D N x (b j))
    (ha : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫) (hz : A (N x) = 0)
    (hf : Orthonormal ℝ f) (htf : ∀ j, ⟪N x,f j⟫ = 0)
    (hS : joCurvature F (Z x) f (fun j => A (f j)) = 0)
    (hu : ContDiffAt ℝ 1 h x) (hv : ContDiffAt ℝ 1 ψ x) :
    let H := ∑ j, ⟪f j,A (f j)⟫
    let K := H ^ 2 - ∑ j, ‖A (f j)‖ ^ 2
    let L := D (D (Function.uncurry F)) (Z x) (N x,0) (N x,0)
    let q := joQ F (Z x) f (fun j => A (f j))
    let c := svCorrection F (Z x) A f
    (∑ j, D (svWeight X (h*ψ) (svC F ∘ Z) j) x (b j)) +
      svNewton X N (h*ψ) (svB F ∘ Z) x =
      joArea X x * (h x * c (svGrad X ψ x) + ψ x * c (svGrad X h x) -
        h x * ψ x * (q + L + 2*H*svC F (Z x) (N x) + K*svB F (Z x) (N x))) := by
  intro H K L q c
  have h₀ : ContDiff ℝ 1 (1 : E → ℝ) := contDiff_const
  have hgrad : svGrad X 1 x = 0 := by simp [svGrad,Pi.one_def]
  have hw := sv_weighted_product (w := h*ψ) (u := (1 : E → ℝ)) hc hi hN hn ht hg hT ha hz hf htf (hu.mul hv) h₀.contDiffAt
  have hs := sv_flux hc hi hN hn ht hg hh hT ha hz hf htf hS h₀
  simp only [one_mul,Pi.one_apply,hgrad,smul_zero,map_zero,sub_zero] at hs
  rw [mul_one,hs,sv_grad_mul hu hv,Pi.one_apply,Pi.mul_apply] at hw
  rw [hw]
  dsimp only [c,svCorrection,H,K,q,L]
  simp only [map_add,map_smul,smul_eq_mul,smul_add,smul_smul,map_sub]
  ring

/-- On a stationary base, the difference between the Jacobi and
energy Hessians consists of the mixed and Newton fluxes. -/
theorem nh_jacobi_point
    (hc : ContDiffAt ℝ 2 X x) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ j, ⟪N y,D X y (b j)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hT : ∀ j, A (D X x (b j)) = D N x (b j))
    (ha : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫) (hz : A (N x) = 0)
    (hf : Orthonormal ℝ f) (htf : ∀ j, ⟪N x,f j⟫ = 0)
    (hS : joCurvature F (Z x) f (fun j => A (f j)) = 0)
    (hp : ∀ v, ⟪N x,i v⟫ = 0) (hd : ∀ v, A (i v) = i (B.toEuclideanLin v))
    (he : HasFDerivAt X (i.toContinuousLinearMap.comp e.toContinuousLinearMap) x)
    (hu : ContDiffAt ℝ 1 h x) (hv : ContDiffAt ℝ 1 ψ x) :
    let J := Function.uncurry F
    let L := fun r : ℝ × E => J
      (X x + r.1 • N x, (1 + r.1 • B).det • N x - i (gapFrameCofactor (1 + r.1 • B) r.2))
    let q := joQ F (Z x) f (fun j => A (f j))
    let w := fun u : E → ℝ => (u x,gapRaise e.symm (D u x))
    (∑ j, D (svWeight X (h*ψ) (svC F ∘ Z) j) x (b j)) +
      svNewton X N (h*ψ) (svB F ∘ Z) x =
      joArea X x * (joP F (Z x) (svGrad X h x) (svGrad X ψ x) - q * h x * ψ x -
        D (D L) 0 (w h) (w ψ)) := by
  intro J L q w
  have h₁ := nh_weighted_flux hc hi hN hn ht hg hh hT ha hz hf htf hS hu hv
  have h₂ := nh_frame_hessian hg hh.self_of_nhds hn hf htf ha hz hp hd (h x) (ψ x)
    (gapRaise e.symm (D h x)) (gapRaise e.symm (D ψ x))
  have h₃ := nh_raised_grad hc hi.self_of_nhds hn ht.self_of_nhds hp he
  dsimp only at h₁ h₂
  rw [h₃,h₃] at h₂
  dsimp only [w,L,J,q]
  rw [h₁,h₂]
  ring

end RemovableSingularityLean.OneSidedCurvature
