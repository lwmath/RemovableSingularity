/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTJetSolution
public import RemovableSingularityLean.LocalGeometry.GraphShape
public import RemovableSingularityLean.LocalGeometry.JOBase
import RemovableSingularityLean.LocalGeometry.JODriftTrace
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.ChartScale
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The scalar equation in the orthonormal graph frame

§2. Use the same chart at the origin and elsewhere.
Normalizing the area vector rescales the vertical Hessian by the inverse
factor, and the radial derivative makes no contribution to its trace.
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

/-- Upward unit normal in graph coordinates. -/
@[expose] noncomputable def nhGraphNormal (I : Plane →ₗᵢ[ℝ] E3) (n : E3)
    (u : Plane → ℝ) (x : Plane) : E3 :=
  I (graphNormalHorizontal (D u x)) + graphNormalVertical (D u x) • n

local notation "X" => (fun (u : Plane → ℝ) (x : Plane) => I x + u x • n)
local notation "N" => nhGraphNormal I n
local notation "Q" => I.toContinuousLinearMap.adjoint
local notation "z" => (fun x => n - I (gradient u x))
local notation "β" => (fun x => graphNormalVertical (D u x))
local notation "G" => (fun y w => F (a + τ • y) w)

theorem nh_graph_normal (I : Plane →ₗᵢ[ℝ] E3) (n : E3) (u : Plane → ℝ) (x : Plane) :
    nhGraphNormal I n u x = graphNormalVertical (D u x) • (n - I (gradient u x)) := by
  rw [nhGraphNormal,graphNormalHorizontal,map_smul,neg_smul,smul_sub,sub_eq_add_neg,add_comm]
  rfl

theorem nh_graph_projection (hi : ∀ w, ⟪n,I w⟫ = 0) :
    ‖Q‖ ≤ 1 ∧ Q n = 0 ∧ ∀ w, Q (I w) = w := by
  refine ⟨?_,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact I.norm_toContinuousLinearMap_le
  · apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left,inner_zero_left]
    exact hi w
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left,← I.inner_map_map v w]
  rfl

private theorem nh_graph_ray {f : E3 → ℝ}
    (hh : ∀ (v : E3) (r : ℝ), f (r • v) = |r| * f v) {r : ℝ} (hr : 0 < r) (v : E3) :
    D f (r • v) = D f v := by
  have he : (fun y => f (r • y)) = r • f := by
    funext y
    rw [hh,abs_of_pos hr]
    rfl
  apply (smul_right_inj hr.ne').mp
  rw [← fderiv_comp_smul,he,fderiv_const_smul_field,Pi.smul_apply]

private theorem nh_graph_mixed {p d : E3} {r : ℝ} (hr : 0 < r)
    (hh : ∀ᶠ y in 𝓝 p, ∀ (v : E3) (s : ℝ), F y (s • v) = |s| * F y v) :
    joH F (p,r • d) = joH F (p,d) := by
  have h : (fun y => gradient (F y) (r • d)) =ᶠ[𝓝 p] fun y => gradient (F y) d := by
    filter_upwards [hh] with y hy
    rw [gradient,gradient,nh_graph_ray hy hr]
  change mixedNormalTrace F p (r • d) = mixedNormalTrace F p d
  unfold mixedNormalTrace
  rw [h.fderiv_eq]

private theorem nh_graph_column {p : E3}
    (hh : ∀ (v : E3) (s : ℝ), F p (s • v) = |s| * F p v)
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (p,z x))
    (hu : ContDiffAt ℝ 2 u x) (w : E3) (v : Plane) :
    joP F (p,N u x) w (D (N u) x v) =
      -joP F (p,z x) w (I ((toDual ℝ Plane).symm (D (D u) x v))) := by
  let R := I.toContinuousLinearMap.comp (toDual ℝ Plane).symm.toContinuousLinearMap
  have hd := ((hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have hv := (contDiff_graphNormalVertical.differentiable (by simp) (D u x)).hasFDerivAt.comp x hd
  have hg := (R.hasFDerivAt.comp x hd).const_sub n
  have hN := hv.fun_smul hg
  have h : N u = fun y => β y • z y := funext (nh_graph_normal I n u)
  have he (v : Plane) : D (N u) x v =
      β x • -I ((toDual ℝ Plane).symm (D (D u) x v)) + D β x v • z x := by
    rw [h,show D (fun y => β y • z y) x = _ from hN.fderiv,
      show D β x = _ from hv.fderiv]
    rfl
  have hs : (fun y => D (F p) (β x • y)) = D (F p) :=
    funext (nh_graph_ray hh (graphNormalVertical_pos _))
  have hd' := fderiv_comp_smul (f := D (F p)) (x := z x) (β x)
  rw [hs] at hd'
  have hP (w v) : joP F (p,z x) w v = β x * joP F (p,N u x) w v := by
    rw [nh_graph_normal]
    exact DFunLike.congr_fun (DFunLike.congr_fun hd' w) v
  have hz : joP F (p,N u x) w (z x) = 0 :=
    (mul_eq_zero.mp ((hP w _).symm.trans (joP_radial hf hh w).2)).resolve_left
      (graphNormalVertical_pos _).ne'
  rw [he,map_add,map_smul,map_smul,map_neg,hz,smul_zero,add_zero,smul_eq_mul,mul_neg,← hP]

open ContinuousLinearMap in
private theorem nh_graph_trace {m : E3} {e : Fin 2 → E3}
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0)
    (hm : ‖m‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪m,e i⟫ = 0)
    (P : E3 →L[ℝ] E3 →L[ℝ] ℝ) (hP : ∀ w, P m w = 0)
    (H : Plane →L[ℝ] Plane →L[ℝ] ℝ) :
    (∑ i, P (e i) (I ((toDual ℝ Plane).symm (H (Q (e i)))))) =
      ∑ i, ∑ j, P (I (b i)) (I (b j)) * H (b i) (b j) := by
  let T := I.toContinuousLinearMap.comp ((toDual ℝ Plane).symm.toContinuousLinearMap.comp
    (H.comp Q))
  let C := ((compL ℝ E3 E3 ℝ).flip T).comp P
  let J := ((compL ℝ (E3 × E3) E3 ℝ).flip (snd ℝ E3 E3)).comp (C.comp (fst ℝ E3 E3))
  have h := (jo_frame_trace hm he ht J).symm.trans
    (jo_frame_trace hn ((b).orthonormal.comp_linearIsometry I) (fun _ => hi _) J)
  obtain ⟨_,hqn,hqi⟩ := nh_graph_projection hi
  have htn : T n = 0 := by simp only [T,comp_apply,hqn,map_zero]
  change (∑ i, P (e i) (T (e i))) + P m (T m) =
    (∑ i, P (I (b i)) (T (I (b i)))) + P n (T n) at h
  rw [hP,htn,map_zero,add_zero,add_zero] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  change P (I (b i)) (I ((toDual ℝ Plane).symm (H (Q (I (b i)))))) = _
  rw [hqi,← (b).sum_repr ((toDual ℝ Plane).symm (H (b i))),map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,OrthonormalBasis.repr_apply_apply,real_inner_comm,
    toDual_symm_apply,mul_comm]

/-- Every solution of either graph equation yields the required ambient
stationarity in every orthonormal frame of the upward tangent plane. -/
theorem nh_graph_curvature
    (hh : ∀ y ∈ Ω, ∀ (v : E3) (s : ℝ), F y (s • v) = |s| * F y v)
    (hf : ∀ y ∈ Ω, ∀ v, v ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,v))
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0)
    (hu : dt_solution F a n τ I H u) (hx : x ∈ ball 0 1)
    (hm : ‖N u x‖ = 1) {e : Fin 2 → E3} (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪N u x,e i⟫ = 0) :
    joCurvature G (X u x,N u x) e (fun i => D (N u) x (Q (e i))) = 0 := by
  have hz : z x ≠ 0 := by
    have h : ⟪n,z x⟫ = 1 := by
      rw [inner_sub_right,hi,real_inner_self_eq_norm_sq,hn,one_pow,sub_zero]
    intro h₀
    rw [h₀,inner_zero_right] at h
    exact zero_ne_one h
  have hF : ContDiffAt ℝ 3 (Function.uncurry G) (X u x,z x) :=
    contDiffAt_chartScale (F := Function.uncurry F) (x₀ := a) (t := τ) (p := (X u x,z x))
      (hf _ (hu.2.2.1 x hx) _ hz)
  have hhom : ∀ᶠ y in 𝓝 (X u x), ∀ (v : E3) (s : ℝ), G y (s • v) = |s| * G y v := by
    have hc : ContinuousAt (fun y : E3 => a + τ • y) (X u x) :=
      continuousAt_const.add ((continuousAt_const (y := τ)).smul continuousAt_id)
    exact (hc.eventually (isOpen_ball.mem_nhds (hu.2.2.1 x hx))).mono fun y hy => hh _ hy
  let P := joP G (X u x,z x)
  have hP (w) : P (N u x) w = 0 := by
    rw [nh_graph_normal,map_smul,smul_apply,
      show P (z x) w = 0 from (joP_radial hF hhom.self_of_nhds w).1,smul_zero]
  have hT := nh_graph_trace hn hi hm he ht P hP (D (D u) x)
  have hH : joH G (X u x,N u x) = τ * mixedNormalTrace F (a + τ • X u x) (z x) := by
    rw [nh_graph_normal,nh_graph_mixed (graphNormalVertical_pos _) hhom]
    change mixedNormalTrace G (X u x) (z x) = _
    rw [mixedNormalTrace_dilate (fun y => F (a + y)) τ (X u x) (z x)]
    unfold mixedNormalTrace
    simp only [fderiv_comp_add_left (f := fun y => gradient (F y) (z x))]
  have heq := dt_equation hh hf hn hi hu x hx
  rw [joCurvature,hH]
  simp only [nh_graph_column (F := G) (p := X u x) (I := I) (n := n) hhom.self_of_nhds hF (hu.1 x hx),Finset.sum_neg_distrib]
  exact sub_eq_zero.mpr (hT.trans heq).symm

end RemovableSingularityLean.OneSidedCurvature
