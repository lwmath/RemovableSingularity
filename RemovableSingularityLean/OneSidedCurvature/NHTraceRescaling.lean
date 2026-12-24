/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHTraceHeightDisk
public import RemovableSingularityLean.OneSidedCurvature.NHNormalSobolev
public import RemovableSingularityLean.OneSidedCurvature.NHTraceGraphBase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Signed and absolute height in the Jacobi trace

§2. Uniqueness identifies the intersection used by the
interior estimates with the one from the Sobolev theorem. The same
constant sign relates their weak covariant Hessians.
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
local notation "U" => ball (0 : Plane) r
local notation "μ" => volume.restrict U
variable {f h : Plane → ℝ} {d : ℝ} {p : ℝ≥0∞}
  {Z : Fin 2 → Fin 2 → Plane → ℝ}

theorem nh_graph_common_height (hr : r < ρ) (hR : R < 1)
    (ht : nhCross u v t ρ R) (hf : nhCross u v f r R)
    (hw : ∀ i j, nhWeakDisk r p (b j) (fun x => D f x (b i)) (Z i j)) :
    (∀ x ∈ U, t x = f x ∧ D t x = D f x) ∧
      ∀ i j, nhWeakDisk r p (b j) (fun x => D t x (b i)) (Z i j) := by
  have he (x) (hx : x ∈ U) : t x = f x :=
    (hf x hx).2.2.2.2.1 _ (ball_subset_ball hR.le (ht x (ball_subset_ball hr.le hx)).2.1)
      (ht x (ball_subset_ball hr.le hx)).2.2.1
  have hd (x) (hx : x ∈ U) : D t x = D f x :=
    (show t =ᶠ[𝓝 x] f from (isOpen_ball.eventually_mem hx).mono he).fderiv_eq
  refine ⟨fun x hx => ⟨he x hx,hd x hx⟩,?_⟩
  intro i j
  refine ⟨?_,(hw i j).2.1,?_⟩
  · intro x hx
    have hc := (ht x (closedBall_subset_ball hr hx)).1.fderiv_right (m := 0) (by decide)
    exact (hc.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  intro ψ hψ hc hs
  rw [(hw i j).2.2 ψ hψ hc hs]
  apply congrArg Neg.neg
  exact setIntegral_congr_fun measurableSet_ball fun y hy => by simp only [hd y hy]

theorem nh_graph_height_sign (Q : E3 →L[ℝ] Plane) (E : Fin 2 → Plane → E3)
    (hD : D h x = d • D t x) (Z : Fin 2 → Fin 2 → Plane → ℝ) :
    let g := fun f => nhChartGradient Q E f x
    let B := fun f W => nhHessianColumn Q E x (fun i => ⟪g f,E i x⟫)
      (nhSlopePartial Q E f W x)
    g h = d • g t ∧ B h (d • Z) = fun i => d • B t Z i := by
  intro g B
  have hg : g h = d • g t := by
    simp only [g,nhChartGradient,hD,smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]
  have hp (k j) : nhSlopePartial Q E h (d • Z) x k j = d * nhSlopePartial Q E t Z x k j := by
    rw [nhSlopePartial,nhSlopePartial,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.smul_apply,hD,smul_apply,smul_eq_mul]
    ring
  refine ⟨hg,?_⟩
  funext i
  simp only [B,nhHessianColumn,hp,hg,real_inner_smul_left,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply congrArg (fun r : ℝ => r • E j x)
  rw [mul_sub,Finset.mul_sum,Finset.mul_sum]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)
    (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)

end RemovableSingularityLean.OneSidedCurvature

/-!
## A uniform modulus for the signed intersection

§2. Choose the coefficient bounds, the two moduli and the
smallness threshold before the center, the scale, the plane and the two
graphs. The signed intersection is defined on a larger disk than the
one supporting its weak Hessian.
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

local notation "V" => ball (0 : Plane) R
local notation "U" => ball (0 : Plane) r
open MeasureTheory
local notation "μ" => volume.restrict U
open scoped ENNReal
variable {l p γ : ℝ} {C : Set E3}
local notation "P" => ENNReal.ofReal p

/-- The extra normalization of the unit ball preserves the common
bounds on the original compact subchart. -/
theorem nh_graph_chord_compose {F₀ : E3 × E3 → ℝ} {w : ℝ → ℝ} {B : ℝ}
    (hseg : ∀ a : E3, ∀ t ∈ Icc (0:ℝ) 1, ∀ x y n m : E3,
      a + t • x ∈ C → a + t • y ∈ C → ‖n‖ = 1 → ‖m‖ = 1 → 0 ≤ ⟪n,m⟫ →
      ∀ s : ℝ, ‖(y,m)-(x,n)‖ ≤ s → ∀ p ∈ segment ℝ (x,n) (y,m),
        let J := chartScale F₀ a t
        ContDiffAt ℝ 3 J p ∧ ‖iteratedFDeriv ℝ 3 J p‖ ≤ B ∧
          ‖iteratedFDeriv ℝ 3 J p - iteratedFDeriv ℝ 3 J (x,n)‖ ≤ w s)
    (c₀ : E3) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1) (a : E3) (hτ : τ ∈ Icc (0:ℝ) 1)
    (x y n m : E3) (hx : c₀ + t₀ • (a + τ • x) ∈ C) (hy : c₀ + t₀ • (a + τ • y) ∈ C)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (ha : 0 ≤ ⟪n,m⟫) (s : ℝ) (hd : ‖(y,m)-(x,n)‖ ≤ s)
    (p : E3 × E3) (hp : p ∈ segment ℝ (x,n) (y,m)) :
    let J := chartScale (chartScale F₀ c₀ t₀) a τ
    ContDiffAt ℝ 3 J p ∧ ‖iteratedFDeriv ℝ 3 J p‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 3 J p - iteratedFDeriv ℝ 3 J (x,n)‖ ≤ w s := by
  intro J
  have he (z : E3) : c₀ + t₀ • (a + τ • z) = (c₀ + t₀ • a) + (t₀*τ) • z := by
    rw [smul_add,mul_smul,add_assoc]
  have hJ : J = chartScale F₀ (c₀ + t₀ • a) (t₀*τ) := by
    funext z
    change F₀ (c₀ + t₀ • (a + τ • z.1),z.2) = _
    rw [he]
    rfl
  rw [hJ]
  rw [he] at hx hy
  exact hseg _ _ ⟨mul_nonneg ht₀.1 hτ.1,(mul_le_of_le_one_left hτ.1 ht₀.2).trans hτ.2⟩
    x y n m hx hy hn hm ha s hd p hp

theorem nh_trace_graph_rescaled_signed (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ < R) (hR : R < 1) (hp : 1 < p)
    {F₀ : E3 × E3 → ℝ} (hC : IsCompact C) (hco : Convex ℝ C)
    (hF₀ : ∀ x ∈ C, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 F₀ (x,z)) :
    ∃ (Δ : ℝ) (ε : ℝ → ℝ), 0 < Δ ∧ (∀ s, 0 ≤ s → 0 ≤ ε s) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
    ∀ c₀ : E3, ∀ t₀ ∈ Icc (0:ℝ) 1,
    let F := fun y w => F₀ (c₀ + t₀ • y,w)
    (∀ y ∈ Ω, ∀ (z : E3) (q : ℝ), F y (q • z) = |q| * F y z) →
    (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
    (∀ y ∈ Ω, ∀ m : E3, ‖m‖ = 1 →
      ‖D (Function.uncurry F) (y,m)‖ ≤ L ∧ ‖D (D (Function.uncurry F)) (y,m)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,m)‖ ≤ L) →
    (∀ y ∈ Ω, ∀ m : E3, ‖m‖ = 1 → ∀ w, ⟪m,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) m w w) →
    ∀ (a n : E3) (τ : ℝ) (I : Plane →ₗᵢ[ℝ] E3) (u v : Plane → ℝ),
      0 < τ → τ ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n,I w⟫ = 0) →
      dt_solution F a n τ I (1/4) u → dt_solution F a n τ I (1/4) v →
      (∀ x ∈ V, c₀ + t₀ • (a + τ • (I x + u x • n)) ∈ C ∧
        c₀ + t₀ • (a + τ • (I x + v x • n)) ∈ C) →
      ((∀ x ∈ ball 0 1, u x < v x) ∨ ∀ x ∈ ball 0 1, v x < u x) →
      ∀ s : ℝ, 0 + s • graphNormalHorizontal (D u 0) ∈ ball (0 : Plane) 1 →
      u 0 + s*graphNormalVertical (D u 0) = v (0 + s • graphNormalHorizontal (D u 0)) →
      |s| ≤ Δ → ∃ t : Plane → ℝ, nhCross u v t ρ R ∧
      let Q := I.toContinuousLinearMap.adjoint
      let X := fun x => I x + u x • n
      let N := nhGraphNormal I n u
      let E := nhGraphFrame I n u
      let G := fun y w => F (a + τ • y) w
      ∀ d : ℝ, |d| = 1 → (∀ x ∈ U, d*t x = |t x|) →
      ∀ Z : Fin 2 → Fin 2 → Plane → ℝ,
      (∀ i j, nhWeakDisk r P (b j) (fun x => D t x (b i)) (Z i j)) →
      ∀ᵐ x ∂μ,
        let e := fun i => E i x
        let g := nhChartGradient Q E t x
        let B := nhHessianColumn Q E x (fun i => ⟪g,e i⟫) (nhSlopePartial Q E t Z x)
        |joJacobi G (X x,N x) e (fun i => D N x (Q (e i)))
          |t x| (d • g) (fun i => d • B i)| ≤ |t x| * ε |s| := by
  have hrR := hrρ.trans hρR
  have hγ : (0:ℝ) < 1/2 := by norm_num
  have hγ' : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨K,d₀,hK,hd₀,_,_,hreg⟩ := nh_regular hl hL (hr.trans hrρ) hρR hR hp hγ hγ'
  obtain ⟨H,hH,hfield⟩ := nh_field hl hL (hr.trans hrR) hR hγ hγ'
  obtain ⟨J,hJ,hjet⟩ := nh_field_jet hl hL (hr.trans hrR) hR hγ hγ'
  obtain ⟨c,k,hc,hk,hshape⟩ := nh_shape_modulus hr hrρ hρR hR hK hJ
  obtain ⟨B,hB,w,hw,ht,hseg⟩ := nh_trace_chord hC hco hF₀
  let A := 1 + L + 4*H + 2*K*K + B
  have hA : 1 ≤ A := by unfold A; linarith only [hL,hH,hB,sq_nonneg K]
  have hA' := zero_lt_one.trans_le hA
  have hL' : L ≤ A := by unfold A; linarith only [hH,hB,sq_nonneg K]
  have hH' : 4*H ≤ A := by unfold A; linarith only [hL,hB,sq_nonneg K]
  have hK' : 2*K*K ≤ A := by unfold A; linarith only [hH,hL,hB]
  have hB' : B ≤ A := by unfold A; linarith only [hL,hH,sq_nonneg K]
  let Δ := min d₀ (1 / (16*A*K))
  let δ := fun s : ℝ => (A+k+2*J*k)*(J*(K*s)^((1:ℝ)/2) + c*s^((3:ℝ)⁻¹))
  let ε := fun s => nhTraceRemainder A (K*s) (δ s) (w (16*A*(K*s)))
  refine ⟨Δ,ε,lt_min hd₀ (by positivity),?_,nh_trace_modulus_tendsto ht hA' hK k J c,?_⟩
  · intro s hs
    have hu := hw (16*A*(K*s))
    unfold ε δ nhTraceRemainder
    positivity
  intro c₀ t₀ ht₀ F hh hf hU hell a n τ I u v hτ hτ' hn hi hu hv hmem ho s hz he hs
  obtain ⟨hs',t,_,hctrl⟩ := hreg F hh hf hU hell a n τ I u v hτ hτ' hn hi hu hv ho s hz he
    (hs.trans (min_le_left ..))
  refine ⟨t,hctrl.1,?_⟩
  intro Q X N E G d hd hdt Z hZ
  have hsmall : 16*A*(K*|s|) ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 16*A*K by positivity)).mp (hs.trans (min_le_right ..))
    rwa [mul_comm |s|,mul_assoc (16*A)] at h
  have h₁ : V ⊆ ball 0 1 := ball_subset_ball hR.le
  have hDN (f : Plane → ℝ) (h : dt_solution F a n τ I (1/4) f) (x) (hx : x ∈ V) :
      ∀ v, ‖D (nhGraphNormal I n f) x v‖ ≤ 2*H*‖v‖ := by
    obtain ⟨h₀,_,_,hP,hV,_⟩ := hfield F hh hf hU hell a n τ I f hτ hτ' hn hi h
    exact nh_graph_derivative_bound (u := f) hn I hx (h₀ x hx).1 (h₀ x hx).2 hP hV
  refine nh_trace_graph_control (δ := δ |s|) hl hL hr hrρ hρR hR hp hh hf hU hell
    hτ hτ' hn hi hu hv hs' hK hH hA hL' hH' hK' hsmall hctrl hd hdt hZ
    (hDN u hu) (hDN v hv) ?_ (hw _) ?_
  · have hj := hjet F hh hf hU hell a n τ I
    intro x hx T hT hTv
    exact hshape u v t |s| p (1/2) hs' (fun y hy => hu.1 y (h₁ hy))
      (fun y hy => hv.1 y (h₁ hy)) (hj u hτ hτ' hn hi hu) (hj v hτ hτ' hn hi hv)
      hctrl x hx I n T A hn hT hTv
  intro x hx heq hm ha hdist z hz
  have hy : c₀ + t₀ • (a + τ • (X x + t x • N x)) ∈ C := by
    rw [show X x + t x • N x = _ from heq]
    exact (hmem _ (hctrl.1 x hx).2.1).2
  obtain ⟨hf',hb,hw'⟩ := nh_graph_chord_compose hseg c₀ ht₀ a (τ := τ)
    ⟨hτ.le,hτ'⟩ _ _ _ _
    (hmem _ (ball_subset_ball hρR.le hx)).1 hy (nh_graph_unit hn hi u x).1 hm ha _ hdist z hz
  exact ⟨hf',hb.trans hB',hw'⟩

end RemovableSingularityLean.OneSidedCurvature
