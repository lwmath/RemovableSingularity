/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHTraceGraphEquation
public import RemovableSingularityLean.LocalGeometry.NHField
public import RemovableSingularityLean.LocalGeometry.JOShapeFrame
public import RemovableSingularityLean.LocalGeometry.NHChoose
import RemovableSingularityLean.LocalGeometry.JOEndo
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# An orthonormal graph frame and a uniform bound for the ambient shape

§2. The fixed projection Q inverts the graph differential
on its range. The normal derivative gives the shape operator on the
target, extended by zero in the normal direction.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "Ω" => ball (0 : E3) 1
variable {F : E3 → E3 → ℝ} {a n : E3} {I : Plane →ₗᵢ[ℝ] E3}
  {u v t : Plane → ℝ} {x : Plane} {τ r ρ R H L : ℝ}

local notation "X" => (fun (u : Plane → ℝ) (x : Plane) => I x + u x • n)
local notation "N" => nhGraphNormal I n
local notation "Q" => I.toContinuousLinearMap.adjoint
local notation "G" => (fun y w => F (a + τ • y) w)
local notation "V" => ball (0 : Plane) R
local notation "U" => ball (0 : Plane) r

theorem nh_graph_motion (I : Plane →ₗᵢ[ℝ] E3) (n : E3)
    (u : Plane → ℝ) (x : Plane) :
    nhGraphNormal I n u x = joMotionN n (I (gradient u x)) 1 := by
  rw [nh_graph_normal,joMotionN,one_smul,joSlopeScale,I.norm_map,
    ← (toDual ℝ Plane).norm_map (gradient u x),toDual_gradient]
  rfl

theorem nh_graph_unit (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0)
    (u : Plane → ℝ) (x : Plane) : ‖N u x‖ = 1 ∧ 0 < ⟪N u x,n⟫ := by
  rw [nh_graph_motion I n]
  exact jo_motion_unit hn (hi _) 1

/-- Rotate the fixed plane basis to the tangent plane by reflection
across the bisector of the two normals. -/
@[expose] noncomputable def nhGraphFrame (I : Plane →ₗᵢ[ℝ] E3) (n : E3)
    (u : Plane → ℝ) (i : Fin 2) (x : Plane) : E3 :=
  let m := nhGraphNormal I n u x
  I (b i) - (⟪m,I (b i)⟫ / (1 + ⟪m,n⟫)) • (m + n)

theorem nh_graph_frame_tangent (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0)
    (u : Plane → ℝ) (x : Plane) :
    Orthonormal ℝ (fun i => nhGraphFrame I n u i x) ∧
      ∀ i, ⟪N u x,nhGraphFrame I n u i x⟫ = 0 := by
  have ht := jo_motion_frame hn ((b).orthonormal.comp_linearIsometry I)
    (fun _ => hi _) (hi (gradient u x)) 1
  unfold joMotionE at ht
  rw [← nh_graph_motion I n] at ht
  exact ht

theorem nh_graph_frame_smooth (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0)
    (hN : ContDiffAt ℝ 1 (N u) x) (i : Fin 2) : ContDiffAt ℝ 1 (nhGraphFrame I n u i) x := by
  have hp := (nh_graph_unit hn hi u x).2
  have hd : 1 + ⟪N u x,n⟫ ≠ 0 := by positivity
  exact contDiffAt_const.sub
    (((hN.inner ℝ contDiffAt_const).div (contDiffAt_const.add (hN.inner ℝ contDiffAt_const))
      hd).smul (hN.add contDiffAt_const))

theorem nh_graph_diff (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 2 (X u) x ∧ ContDiffAt ℝ 1 (N u) x ∧
    (∀ v, ⟪N u x,D (X u) x v⟫ = 0) ∧ ∀ v, Q (D (X u) x v) = v := by
  have hD := hu.fderiv_right (m := 1) (by decide)
  have hc : ContDiffAt ℝ 1 (fun y => graphNormalHorizontal (D u y)) x :=
    (contDiff_graphNormalHorizontal.of_le (by simp)).contDiffAt.comp x hD
  have hv : ContDiffAt ℝ 1 (fun y => graphNormalVertical (D u y)) x :=
    (contDiff_graphNormalVertical.of_le (by simp)).contDiffAt.comp x hD
  have h := I.toContinuousLinearMap.hasFDerivAt.fun_add
    ((hu.differentiableAt (by decide)).hasFDerivAt.smul_const n)
  have he (v) : D (X u) x v = I v + D u x v • n := DFunLike.congr_fun h.fderiv v
  obtain ⟨_,hqn,hqi⟩ := nh_graph_projection hi
  refine ⟨I.toContinuousLinearMap.contDiff.contDiffAt.add (hu.smul contDiffAt_const),
    (I.toContinuousLinearMap.contDiff.contDiffAt.comp x hc).add (hv.smul contDiffAt_const),?_,?_⟩
  · intro v
    rw [he,nh_graph_normal,real_inner_smul_left,inner_add_right,real_inner_smul_right,
      inner_sub_left,hi,I.inner_map_map,inner_gradient_left,inner_sub_left,real_inner_comm n (I (gradient u x)),
      hi,real_inner_self_eq_norm_sq,hn,one_pow,sub_zero,mul_one,zero_sub,neg_add_cancel,mul_zero]
  intro v
  rw [he,map_add,hqi,map_smul,hqn,smul_zero,add_zero]

theorem nh_graph_derivative_bound {γ : ℝ} (hn : ‖n‖ = 1) (I : Plane →ₗᵢ[ℝ] E3)
    (hx : x ∈ V) :
    let P := fun y => graphNormalHorizontal (D u y)
    let d := fun y => graphNormalVertical (D u y)
    ContDiffAt ℝ 1 P x → ContDiffAt ℝ 1 d x → nhBound V γ H (D P) → nhBound V γ H (D d) →
    ∀ v, ‖D (nhGraphNormal I n u) x v‖ ≤ 2*H*‖v‖ := by
  intro P d hc hv hP hd v
  have h₁ := (hc.differentiableAt one_ne_zero).hasFDerivAt
  have h₂ := (hv.differentiableAt one_ne_zero).hasFDerivAt
  have h := (I.toContinuousLinearMap.hasFDerivAt.comp x h₁).fun_add (h₂.smul_const n)
  rw [show D (nhGraphNormal I n u) x = _ from h.fderiv]
  change ‖I (D P x v) + D d x v • n‖ ≤ _
  refine (norm_add_le ..).trans ?_
  rw [I.norm_map,norm_smul,hn,mul_one,two_mul,add_mul]
  exact add_le_add ((D P x).le_of_opNorm_le (hP.1 x hx) v)
    ((D d x).le_of_opNorm_le (hd.1 x hx) v)

theorem nh_graph_tangent_inverse (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0)
    (hu : ContDiffAt ℝ 2 u x) {w : E3} (hw : ⟪N u x,w⟫ = 0) :
    D (X u) x (Q w) = w := by
  obtain ⟨_,_,ht,hq⟩ := nh_graph_diff hn hi hu
  obtain ⟨v,hv⟩ := (jo_patch_range (nh_graph_unit hn hi u x).1
    (Function.LeftInverse.injective hq) ht _).mp hw
  rw [← hv,hq]

/-- The extension is symmetric, annihilates the normal and has a
uniform norm bound in terms of the two normal components. -/
theorem nh_graph_shape_bound (hH : 0 < H) (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0)
    (hu : ContDiffAt ℝ 2 u x) (hd : ∀ v, ‖D (N u) x v‖ ≤ 2*H*‖v‖) :
    ∃ T : E3 →L[ℝ] E3, (∀ v, T (D (X u) x v) = D (N u) x v) ∧
      (∀ v w, ⟪T v,w⟫ = ⟪v,T w⟫) ∧ T (N u x) = 0 ∧ ‖T‖ ≤ 4*H := by
  obtain ⟨hX,hN,_,hq⟩ := nh_graph_diff hn hi hu
  have ht : ∀ᶠ y in 𝓝 x, ∀ v, ⟪N u y,D (X u) y v⟫ = 0 :=
    (hu.eventually (by simp)).mono fun _ hy => (nh_graph_diff hn hi hy).2.2.1
  have hm (y) := (nh_graph_unit hn hi u y).1
  obtain ⟨T,hT,hs,h₀⟩ := jo_shape_extension hX (Function.LeftInverse.injective hq)
    (hN.differentiableAt one_ne_zero) (Eventually.of_forall hm) ht
  refine ⟨T,hT,hs,h₀,T.opNorm_le_bound (by positivity) ?_⟩
  intro v
  let w := v - ⟪N u x,v⟫ • N u x
  have hw : ⟪N u x,w⟫ = 0 := by
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hm,one_pow,mul_one,sub_self]
  have hw' : ‖w‖ ≤ 2*‖v‖ := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul,hm,mul_one,Real.norm_eq_abs,two_mul]
    exact add_le_add le_rfl (by simpa only [hm,one_mul] using abs_real_inner_le_norm (N u x) v)
  have hq' := (Q).le_of_opNorm_le (nh_graph_projection hi).1 w
  rw [one_mul] at hq'
  have he : T v = D (N u) x (Q w) := by
    rw [← hT,nh_graph_tangent_inverse hn hi hu hw]
    simp only [w,map_sub,map_smul,h₀,smul_zero,sub_zero]
  rw [he]
  refine (hd _).trans ((mul_le_mul_of_nonneg_left (hq'.trans hw') (by positivity)).trans_eq ?_)
  ring

end RemovableSingularityLean.OneSidedCurvature

/-!
## Pulling the target graph back to the base disk

§2. Differentiating the normal intersection gives the
orthogonality of the target normal and the pullback of its derivative.
The chord estimate only uses first derivatives of this intersection.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "Ω" => ball (0 : E3) 1
variable {F : E3 → E3 → ℝ} {a n : E3} {I : Plane →ₗᵢ[ℝ] E3}
  {u v t : Plane → ℝ} {x : Plane} {τ r ρ R H L : ℝ}

local notation "X" => (fun (u : Plane → ℝ) (x : Plane) => I x + u x • n)
local notation "N" => nhGraphNormal I n
local notation "Q" => I.toContinuousLinearMap.adjoint
local notation "G" => (fun y w => F (a + τ • y) w)
local notation "V" => ball (0 : Plane) R
local notation "U" => ball (0 : Plane) r
local notation "φ" => (fun x => x + t x • graphNormalHorizontal (D u x))
local notation "Y" => (fun x => X u x + t x • N u x)
local notation "M" => (fun x => N v (φ x))
local notation "E" => nhGraphFrame I n u

theorem nh_graph_lift (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0)
    (hu : ContDiffAt ℝ 2 u x) (hc : nhCross u v t ρ R)
    (hv : ∀ y ∈ V, ContDiffAt ℝ 2 v y) (hx : x ∈ ball 0 ρ) :
    Y x = X v (φ x) ∧ ContDiffAt ℝ 1 M x ∧ ‖M x‖ = 1 ∧ 0 ≤ ⟪N u x,M x⟫ ∧
    (∀ w, ⟪M x,D Y x w⟫ = 0) ∧
    ∀ T : E3 →L[ℝ] E3, (∀ z, T (D (X v) (φ x) z) = D (N v) (φ x) z) →
      ∀ w, T (D Y x w) = D M x w := by
  obtain ⟨ht,hy,_,hdiv,_⟩ := hc x hx
  have he (y) (hy : y ∈ ball 0 ρ) : Y y = X v (φ y) := by
    dsimp only
    rw [← (hc y hy).2.2.1,nhGraphNormal,map_add,map_smul,add_smul,mul_smul,smul_add,
      add_add_add_comm]
  have hev : Y =ᶠ[𝓝 x] X v ∘ φ := (isOpen_ball.eventually_mem hx).mono he
  have hd : ContDiffAt ℝ 1 (fun z => graphNormalHorizontal (D u z)) x :=
    (contDiff_graphNormalHorizontal.of_le (by simp)).contDiffAt.comp x
      (hu.fderiv_right (by decide))
  have hφ : ContDiffAt ℝ 1 φ x := contDiffAt_id.add (ht.smul hd)
  obtain ⟨hX,hN,horth,_⟩ := nh_graph_diff hn hi (hv _ hy)
  have hY (w) : D Y x w = D (X v) (φ x) (D φ x w) := by
    rw [hev.fderiv_eq,fderiv_comp (f := φ) (g := X v) x (hX.differentiableAt (by decide))
      (hφ.differentiableAt one_ne_zero)]
    rfl
  refine ⟨he x hx,hN.comp (f := φ) (g := N v) x hφ,(nh_graph_unit hn hi v (φ x)).1,?_,?_,?_⟩
  · change 0 ≤ ⟪N u x,N v (φ x)⟫
    rw [nh_graph_normal I n v,real_inner_smul_right]
    refine mul_nonneg (graphNormalVertical_pos _).le ?_
    rw [nhGraphNormal,inner_add_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
      real_inner_comm n _,hi,I.inner_map_map,real_inner_comm (gradient v _),inner_gradient_left,
      real_inner_self_eq_norm_sq,hn,one_pow,real_inner_smul_left,hi,mul_zero,sub_zero,mul_one,
      zero_sub,add_comm,← sub_eq_add_neg]
    exact (by norm_num : (0:ℝ) ≤ 1/2).trans hdiv
  · intro w
    rw [hY]
    exact horth _
  intro T hT w
  rw [hY,hT,show D M x = _ from fderiv_comp (f := φ) (g := N v) x (hN.differentiableAt one_ne_zero)
    (hφ.differentiableAt one_ne_zero)]
  rfl

private theorem nh_graph_tilt {m n : E3} {c : ℝ} (hc : 0 ≤ c)
    (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) (ha : 0 ≤ ⟪n,m⟫)
    (h : ∀ w, ⟪n,w⟫ = 0 → |⟪m,w⟫| ≤ c * ‖w‖) : ‖m-n‖ ≤ 2*c := by
  let w := m - ⟪n,m⟫ • n
  have hw : ⟪n,w⟫ = 0 := by
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,sub_self]
  have hw' : ‖w‖ ≤ c := by
    rcases (norm_nonneg w).eq_or_lt with hz | hp
    · exact hz ▸ hc
    apply (mul_le_mul_iff_left₀ hp).mp
    have he : ‖w‖*‖w‖ = ⟪m,w⟫ := by
      conv_lhs => rw [← sq,← real_inner_self_eq_norm_sq,show w = m - ⟪n,m⟫ • n from rfl,
        inner_sub_left,real_inner_smul_left]
      rw [show ⟪n,m - ⟪n,m⟫ • n⟫ = 0 from hw,mul_zero,sub_zero]
    exact he.le.trans ((le_abs_self _).trans (h w hw))
  have hw₂ : ‖w‖^2 = 1-⟪n,m⟫^2 := by
    unfold w
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,real_inner_smul_left,
      show ⟪n,m - ⟪n,m⟫ • n⟫ = 0 from hw,mul_zero,sub_zero,inner_sub_right,
      real_inner_smul_right,real_inner_comm n m,real_inner_self_eq_norm_sq,hm,one_pow,sq]
  have hb : ⟪n,m⟫ ≤ 1 := by simpa only [hn,hm,one_mul] using real_inner_le_norm n m
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),norm_sub_sq_real,hn,hm,real_inner_comm n m]
  nlinarith only [hw₂,pow_le_pow_left₀ (norm_nonneg w) hw' 2,
    mul_nonneg ha (sub_nonneg.mpr hb),sq_nonneg c]

theorem nh_graph_chord {s : ℝ} (hL : 1 ≤ L) (hs : 0 ≤ s)
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0) (hu : ContDiffAt ℝ 2 u x)
    (ht : ContDiffAt ℝ 1 t x) (hb : |t x| ≤ s) (hdt : ‖D t x‖ ≤ L*s)
    (hd : ∀ v, ‖D (N u) x v‖ ≤ L*‖v‖)
    {m : E3} (hm : ‖m‖ = 1) (ha : 0 ≤ ⟪N u x,m⟫)
    (ho : ∀ v, ⟪m,D Y x v⟫ = 0) :
    ‖(Y x,m)-(X u x,N u x)‖ ≤ 16*L*s := by
  have h₀ := zero_le_one.trans hL
  have hu' := (nh_graph_unit hn hi u x).1
  obtain ⟨hX,hN,_,_⟩ := nh_graph_diff hn hi hu
  have hY := ((hX.differentiableAt (by decide)).hasFDerivAt.fun_add
    ((ht.differentiableAt one_ne_zero).hasFDerivAt.fun_smul
      (hN.differentiableAt one_ne_zero).hasFDerivAt))
  rw [Prod.mk_sub_mk,add_sub_cancel_left,Prod.norm_mk,norm_smul,hu',mul_one,Real.norm_eq_abs]
  refine max_le (hb.trans (le_mul_of_one_le_left hs (by linarith only [hL]))) ?_
  refine (nh_graph_tilt (c := 2*L*s) (by positivity) hm hu' ha ?_).trans
    (by linarith only [mul_nonneg h₀ hs])
  intro w hw
  have h := ho (Q w)
  rw [hY.fderiv] at h
  change ⟪m,D (X u) x (Q w) + (t x • D (N u) x (Q w) + D t x (Q w) • N u x)⟫ = 0 at h
  rw [nh_graph_tangent_inverse hn hi hu hw,inner_add_right] at h
  rw [eq_neg_of_add_eq_zero_left h,abs_neg]
  refine (abs_real_inner_le_norm ..).trans ?_
  rw [hm,one_mul]
  have hq := (Q).le_of_opNorm_le (nh_graph_projection hi).1 w
  rw [one_mul] at hq
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,hu',mul_one,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul hb (hd _) (norm_nonneg _) hs)
    ((D t x).le_of_opNorm_le hdt _)).trans ?_
  rw [show s*(L*‖Q w‖) + L*s*‖Q w‖ = 2*L*s*‖Q w‖ by ring]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

end RemovableSingularityLean.OneSidedCurvature
