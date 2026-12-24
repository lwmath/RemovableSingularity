/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHTraceGraphGeometry
public import RemovableSingularityLean.LocalGeometry.NHWeakFieldGraph
public import RemovableSingularityLean.OneSidedCurvature.NHTraceHeightDisk
public import RemovableSingularityLean.OneSidedCurvature.NHTraceContinuity
import RemovableSingularityLean.LocalGeometry.JOWeakNormal
import RemovableSingularityLean.LocalGeometry.ChartScaleBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The weak base normal and the stationary target shape

§2. Compute the normal derivatives in the common coordinates
and lift the target shape from the shifted footpoint to the base.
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

open MeasureTheory
open scoped ENNReal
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
local notation "μ" => volume.restrict U
variable {l p δ A : ℝ}
local notation "P" => ENNReal.ofReal p

/-- The graph estimates supply the weak Hessian of its normal in
the same ordering as the weak Codazzi calculation. -/
theorem nh_graph_normal_weak (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrR : r < R) (hR : R < 1) (hp : 1 < p)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (q : ℝ), F y (q • z) = |q| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hU : ∀ y ∈ Ω, ∀ m : E3, ‖m‖ = 1 →
      ‖D (Function.uncurry F) (y,m)‖ ≤ L ∧ ‖D (D (Function.uncurry F)) (y,m)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,m)‖ ≤ L)
    (hell : ∀ y ∈ Ω, ∀ m : E3, ‖m‖ = 1 → ∀ w, ⟪m,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) m w w)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0)
    (hu : dt_solution F a n τ I (1/4) u) :
    ∃ h : Fin 2 → Fin 2 → Plane → E3, (∀ i j, MemLp (h i j) P μ) ∧
      ∀ i j, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        (∫ y in U, ψ y • h i j y) = -(∫ y in U, D ψ y (b j) • D (N u) y (b i)) := by
  obtain ⟨_,_,hw⟩ := nh_weak_field_graph hl hL hr (hrR.trans hR) hp
  obtain ⟨g,hg,hψ⟩ := hw F hh hf hU hell a n τ I u hτ hτ' hn hi hu
  obtain ⟨_,_,h⟩ := jo_weak_normal hrR (ENNReal.one_le_ofReal.mpr hp.le)
    (fun y hy => hu.1 y (ball_subset_ball hR.le hy)) (fun i j k => (hg i j k).2.1) hψ hn hi
  have he : N u = fun y => ‖n - I (gradient u y)‖⁻¹ • (n - I (gradient u y)) := by
    funext y
    rw [nh_graph_motion I n,joMotionN,one_smul,joSlopeScale,jo_normal_length hn (hi _)]
  rw [he]
  refine ⟨_,fun i j => (h i j).2.1,fun i j ψ hd hc hs => ?_⟩
  exact ((h i j).2.2 ψ hd hc hs).2

theorem nh_graph_scaled_hessian {x m : E3} (hτ : τ ∈ Icc (0:ℝ) 1)
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (a + τ • x,m))
    (hL : ‖D (D (Function.uncurry F)) (a + τ • x,m)‖ ≤ L) :
    ‖D (D (Function.uncurry G)) (x,m)‖ ≤ L := by
  have h := norm_iteratedFDeriv_chartScale_le (x₀ := a) (p := (x,m))
    (F := Function.uncurry F) hτ hf (by decide : 2 ≤ 3)
  simp only [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at h
  exact h.trans hL

theorem nh_graph_target (hρR : ρ < R) (hR : R < 1) (hH : 0 < H) (hA : 4*H ≤ A)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (q : ℝ), F y (q • z) = |q| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0)
    (hu : dt_solution F a n τ I (1/4) u) (hv : dt_solution F a n τ I (1/4) v)
    (hc : nhCross u v t ρ R) (hx : x ∈ ball 0 ρ)
    (hd : ∀ w, ‖D (N v) (φ x) w‖ ≤ 2*H*‖w‖)
    (hδ : ∀ T : E3 →L[ℝ] E3, ‖T‖ ≤ A →
      (∀ w, T (D (X v) (φ x) w) = D (N v) (φ x) w) →
      ∀ w : Plane, ‖w‖ ≤ 1 → ‖T (D (X u) x w) - D (N u) x w‖ ≤ δ) :
    ∃ (T : E3 →L[ℝ] E3) (f : Fin 2 → E3),
      (∀ w, T (D Y x w) = D M x w) ∧ (∀ w z, ⟪T w,z⟫ = ⟪w,T z⟫) ∧ T (M x) = 0 ∧
      ‖T‖ ≤ A ∧ (∀ i, ‖T (E i x) - D (N u) x (Q (E i x))‖ ≤ δ) ∧
      Orthonormal ℝ f ∧ (∀ i, ⟪M x,f i⟫ = 0) ∧
      joCurvature G (Y x,M x) f (fun i => T (f i)) = 0 := by
  have hsub : V ⊆ ball 0 1 := ball_subset_ball hR.le
  have hx' := hu.1 x (hsub (ball_subset_ball hρR.le hx))
  have hy : φ x ∈ ball 0 1 := hsub (hc x hx).2.1
  have hv' := hv.1 _ hy
  obtain ⟨he,_,hm,_,_,hpull⟩ := nh_graph_lift hn hi hx' hc (fun y hy => hv.1 y (hsub hy)) hx
  obtain ⟨T,hT,hs,h₀,hb⟩ := nh_graph_shape_bound hH hn hi hv' hd
  let f := fun i => nhGraphFrame I n v i (φ x)
  obtain ⟨hef,htf⟩ := nh_graph_frame_tangent hn hi v (φ x)
  obtain ⟨he',hte⟩ := nh_graph_frame_tangent hn hi u x
  refine ⟨T,f,hpull T hT,hs,h₀,hb.trans hA,?_,hef,htf,?_⟩
  · intro i
    have hq := (Q).le_of_opNorm_le (nh_graph_projection hi).1 (E i x)
    rw [show ‖E i x‖ = 1 from he'.1 i,mul_one] at hq
    have h := hδ T (hb.trans hA) hT _ hq
    rw [nh_graph_tangent_inverse hn hi hx' (hte i)] at h
    exact h
  have hcol : (fun i => T (f i)) = fun i => D (N v) (φ x) (Q (f i)) := by
    funext i
    rw [← hT,nh_graph_tangent_inverse hn hi hv' (htf i)]
  rw [he,hcol]
  exact nh_graph_curvature hh hf hn hi hv hy hm hef htf

end RemovableSingularityLean.OneSidedCurvature

/-!
## Pointwise trace control on two classical graphs

§2. The chain rule and the two equations yield the trace
estimate for the given signed height. The choice of uniform moduli on
a compact subchart only enters the two error estimates.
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

open MeasureTheory
open scoped ENNReal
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
local notation "μ" => volume.restrict U
variable {l p δ A s d σ K : ℝ} {C : Set E3}
local notation "P" => ENNReal.ofReal p
local notation "W" => ball (0 : Plane) ρ

theorem nh_trace_graph_control (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ < R) (hR : R < 1) (hp : 1 < p)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (q : ℝ), F y (q • z) = |q| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hU : ∀ y ∈ Ω, ∀ m : E3, ‖m‖ = 1 →
      ‖D (Function.uncurry F) (y,m)‖ ≤ L ∧ ‖D (D (Function.uncurry F)) (y,m)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,m)‖ ≤ L)
    (hell : ∀ y ∈ Ω, ∀ m : E3, ‖m‖ = 1 → ∀ w, ⟪m,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) m w w)
    (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,I w⟫ = 0)
    (hu : dt_solution F a n τ I (1/4) u) (hv : dt_solution F a n τ I (1/4) v)
    (hs : 0 < s) (hK : 0 < K) (hH : 0 < H) (hA : 1 ≤ A) (hLA : L ≤ A)
    (hH' : 4*H ≤ A) (hK' : 2*K*K ≤ A) (hsmall : 16*A*(K*s) ≤ 1)
    (hc : nhControl u v t ρ R p (1/2) K s)
    (hd : |d| = 1) (hdt : ∀ x ∈ U, d*t x = |t x|)
    {Z : Fin 2 → Fin 2 → Plane → ℝ}
    (hZ : ∀ i j, nhWeakDisk r P (b j) (fun x => D t x (b i)) (Z i j))
    (hdu : ∀ x ∈ V, ∀ w, ‖D (N u) x w‖ ≤ 2*H*‖w‖)
    (hdv : ∀ x ∈ V, ∀ w, ‖D (N v) x w‖ ≤ 2*H*‖w‖)
    (hδ : ∀ x ∈ U, ∀ T : E3 →L[ℝ] E3, ‖T‖ ≤ A →
      (∀ w, T (D (X v) (φ x) w) = D (N v) (φ x) w) →
      ∀ w : Plane, ‖w‖ ≤ 1 → ‖T (D (X u) x w) - D (N u) x w‖ ≤ δ)
    (hσ : 0 ≤ σ)
    (hseg : ∀ x ∈ W, Y x = X v (φ x) → ‖M x‖ = 1 → 0 ≤ ⟪N u x,M x⟫ →
      ‖(Y x,M x)-(X u x,N u x)‖ ≤ 16*A*(K*s) →
      ∀ z ∈ segment ℝ (X u x,N u x) (Y x,M x),
        let J := Function.uncurry G
        ContDiffAt ℝ 3 J z ∧ ‖iteratedFDeriv ℝ 3 J z‖ ≤ A ∧
          ‖iteratedFDeriv ℝ 3 J z - iteratedFDeriv ℝ 3 J (X u x,N u x)‖ ≤ σ) :
    ∀ᵐ x ∂μ,
      let e := fun i => E i x
      let g := nhChartGradient Q E t x
      let B := nhHessianColumn Q E x (fun i => ⟪g,e i⟫) (nhSlopePartial Q E t Z x)
      |joJacobi G (X u x,N u x) e (fun i => D (N u) x (Q (e i)))
        |t x| (d • g) (fun i => d • B i)| ≤ |t x| * nhTraceRemainder A (K*s) δ σ := by
  have hsub : U ⊆ W := ball_subset_ball hrρ.le
  have hk : closedBall (0 : Plane) r ⊆ W := closedBall_subset_ball hrρ
  have hV : W ⊆ V := ball_subset_ball hρR.le
  have h₁ : V ⊆ ball 0 1 := ball_subset_ball hR.le
  have huv (x) (hx : x ∈ V) := hu.1 x (h₁ hx)
  have hvv (x) (hx : x ∈ V) := hv.1 x (h₁ hx)
  have hX (x) (hx : x ∈ V) := nh_graph_diff hn hi (huv x hx)
  have hE (x) := nh_graph_frame_tangent hn hi u x
  have hm (x) := (nh_graph_unit hn hi u x).1
  have hy (x) (hx : x ∈ W) := (hc.1 x hx).2.1
  have hY (x) (hx : x ∈ W) := nh_graph_lift hn hi (huv x (hV hx)) hc.1 hvv hx
  have h₀ := zero_le_one.trans hA
  have hdN (x) (hx : x ∈ V) (w) : ‖D (N u) x w‖ ≤ A*‖w‖ :=
    (hdu x hx w).trans (mul_le_mul_of_nonneg_right (by linarith only [hH',hH]) (norm_nonneg _))
  have hb (x) (hx : x ∈ W) : |t x| ≤ K*s := hc.2.2.1.1 x hx
  have hD (x) (hx : x ∈ W) : 2*‖D t x‖ ≤ A*|t x| := by
    calc
      _ ≤ 2*(K*s) := mul_le_mul_of_nonneg_left (hc.2.2.2.1.1 x hx) (by positivity)
      _ ≤ 2*(K*(K*|t x|)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hc.2.2.2.2.1 x hx) hK.le) (by positivity)
      _ = 2*K*K*|t x| := by simp only [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hK' (abs_nonneg _)
  have hm₂ (x m : E3) (hx : a + τ • x ∈ Ω) (hm : ‖m‖ = 1) :
      ‖D (D (Function.uncurry G)) (x,m)‖ ≤ A :=
    (nh_graph_scaled_hessian ⟨hτ.le,hτ'⟩
      (hf _ hx m (norm_ne_zero_iff.mp (hm.trans_ne one_ne_zero))) (hU _ hx m hm).2.1).trans hLA
  obtain ⟨h,hLp,hw⟩ := nh_graph_normal_weak hl hL hr (hrρ.trans hρR) hR hp
    hh hf hU hell hτ hτ' hn hi hu
  refine nh_trace_disk (F := G) («X» := X u) («N» := N u) («M» := M) («E» := E) («Q» := Q)
    (t := t) (Z := Z) (H := K) (s := s) (δ := δ) (hrρ.trans hρR)
    (ENNReal.one_le_ofReal.mpr hp.le) hA hσ (fun x hx => (hX x hx).1)
    (fun x hx => (hX x hx).2.1) (fun x _ => hm x)
    (fun x hx => (hX x hx).2.2.1) hLp hw (nh_graph_projection hi).1
    (fun x hx => (hX x hx).2.2.2)
    (fun i x hx => nh_graph_frame_smooth hn hi (hX x hx).2.1 i)
    (fun x _ => (hE x).1) (fun x _ => (hE x).2)
    (fun x hx => (hc.1 x (hk hx)).1) hZ hd hdt
    (fun x hx => ⟨hb x (hsub hx),hD x (hsub hx)⟩) hsmall
    (fun x hx => (hY x (hk hx)).2.1)
    (fun x hx => ⟨(hY x (hsub hx)).2.2.1,(hY x (hsub hx)).2.2.2.1⟩)
    (fun x hx => (hY x (hsub hx)).2.2.2.2.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hc' : ContinuousAt (fun y : E3 => a + τ • y) (X u x) :=
      continuousAt_const.add ((continuousAt_const (y := τ)).smul continuousAt_id)
    exact (hc'.eventually (isOpen_ball.mem_nhds (hu.2.2.1 x (h₁ (hV (hsub hx)))))).mono
      fun _ hy => hh _ hy
  · intro x hx
    rw [(hY x (hsub hx)).1]
    exact hh _ (hv.2.2.1 _ (h₁ (hy x (hsub hx))))
  · intro x hx
    refine ⟨hm₂ _ _ (hu.2.2.1 x (h₁ (hV (hsub hx)))) (hm x),hm₂ _ _ ?_
      (hY x (hsub hx)).2.2.1⟩
    rw [(hY x (hsub hx)).1]
    exact hv.2.2.1 _ (h₁ (hy x (hsub hx)))
  · intro x hx
    have hx' := hk hx
    obtain ⟨he,_,hm',ha,ho,_⟩ := hY x hx'
    have hdt' : ‖D t x‖ ≤ A*(K*s) := by
      have ht' := (hD x hx').trans (mul_le_mul_of_nonneg_left (hb x hx') h₀)
      linarith only [ht',norm_nonneg (D t x)]
    exact hseg x hx' he hm' ha (nh_graph_chord hA (by positivity) hn hi (huv x (hV hx'))
      (hc.1 x hx').1 (hb x hx') hdt' (hdN x (hV hx')) hm' ha ho)
  · intro x hx i
    have hq := (Q).le_of_opNorm_le (nh_graph_projection hi).1 (E i x)
    rw [show ‖E i x‖ = 1 from (hE x).1.1 i,mul_one] at hq
    exact (hdN x (hV (hsub hx)) _).trans (mul_le_of_le_one_right h₀ hq)
  · intro x hx
    exact nh_graph_curvature hh hf hn hi hu (h₁ (hV (hsub hx))) (hm x) (hE x).1 (hE x).2
  intro x hx
  exact nh_graph_target hρR hR hH hH' hh hf hn hi hu hv hc.1 (hsub hx)
    (hdv _ (hy x (hsub hx))) (hδ x hx)

end RemovableSingularityLean.OneSidedCurvature
