/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHTraceRescaling
public import RemovableSingularityLean.Foundations.Variation
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedChart
import Mathlib.Tactic.Linarith
import RemovableSingularityLean.OneSidedCurvature.HigherChartTransport

/-!
# The Jacobi trace estimate for the normal height

§2. On a fixed compact subchart, both graph
equations give the contraction for the actual positive height and its
weak Hessian. The modulus tends to zero with the central height.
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

local notation "V" => ball (0 : Plane) R
local notation "U" => ball (0 : Plane) r
open MeasureTheory
local notation "μ" => volume.restrict U
open scoped ENNReal
variable {l p γ : ℝ} {C : Set E3}
local notation "P" => ENNReal.ofReal p

/-- The central intersection determines the same positive height in
the Sobolev and trace estimates. The choice of base sheet is arbitrary.
The matrix W gives its weak second derivatives in fixed coordinates. -/
theorem nh_trace_graph_rescaled (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrR : r < R) (hR : R < 1) (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1)
    {F₀ : E3 × E3 → ℝ} (hC : IsCompact C) (hco : Convex ℝ C)
    (hF₀ : ∀ x ∈ C, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 F₀ (x,z)) :
    ∃ (K Δ : ℝ) (ε : ℝ → ℝ), 0 < K ∧ 0 < Δ ∧ Δ ≤ 1 ∧ K*Δ ≤ 1/2 ∧
      (∀ s, 0 ≤ s → 0 ≤ ε s) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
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
      |s| ≤ Δ → 0 < |s| ∧ ∃ t : Plane → ℝ, t 0 = s ∧ nhCross u v t r R ∧
      let h := fun x => |t x|
      let Q := I.toContinuousLinearMap.adjoint
      let X := fun x => I x + u x • n
      let N := nhGraphNormal I n u
      let E := nhGraphFrame I n u
      let G := fun y w => F (a + τ • y) w
      (∀ x ∈ U, 0 < h x ∧ ContDiffAt ℝ 1 h x ∧ |s| ≤ K*h x) ∧
      nhBound U γ (K*|s|) h ∧ nhBound U γ (K*|s|) (D h) ∧
      MemLp h P μ ∧ lpNorm h P μ ≤ K*|s| ∧
      (∀ i : Fin 2, nhWeakDisk r P (b i) h (fun x => D h x (b i)) ∧
        lpNorm (fun x => D h x (b i)) P μ ≤ K*|s|) ∧
      ∃ W : Fin 2 → Fin 2 → Plane → ℝ,
        (∀ i j, nhWeakDisk r P (b j) (fun x => D h x (b i)) (W i j) ∧ lpNorm (W i j) P μ ≤ K*|s|) ∧
        ∀ᵐ x ∂μ,
          let e := fun i => E i x
          let g := nhChartGradient Q E h x
          let B := nhHessianColumn Q E x (fun i => ⟪g,e i⟫) (nhSlopePartial Q E h W x)
          |joJacobi G (X x,N x) e (fun i => D N x (Q (e i))) (h x) g B| ≤ h x * ε |s| := by
  obtain ⟨ρ,hrρ,hρR⟩ := exists_between hrR
  obtain ⟨Δ,ε,hΔ,hε,ht,htrace⟩ := nh_trace_graph_rescaled_signed hl hL hr hrρ hρR hR hp
    hC hco hF₀
  obtain ⟨K,δ,hK,hδ,hδ',hk,hreg⟩ := nh_normal_sobolev hl hL hr hrR hR hp hγ hγ'
  refine ⟨K,min Δ δ,ε,hK,lt_min hΔ hδ,(min_le_right ..).trans hδ',
    (mul_le_mul_of_nonneg_left (min_le_right ..) hK.le).trans hk,hε,ht,?_⟩
  intro c₀ t₀ ht₀ F hh hf hU hell a n τ I u v hτ hτ' hn hi hu hv hmem ho s hz he hs
  obtain ⟨t,hc,htr⟩ := htrace c₀ t₀ ht₀ hh hf hU hell a n τ I u v hτ hτ' hn hi hu hv hmem ho s hz he
    (hs.trans (min_le_left ..))
  obtain ⟨hs',f,hf₀,hc',hpos,hb,hD,hLp,hlp,hw,d,hd,hd',Z,hZ⟩ :=
    hreg F hh hf hU hell a n τ I u v hτ hτ' hn hi hu hv ho s hz he (hs.trans (min_le_right ..))
  refine ⟨hs',f,hf₀,hc',?_⟩
  intro h Q X N E G
  refine ⟨?_,hb,hD,hLp,hlp,hw,d • Z,fun i j => ⟨(hZ i j).2.1,(hZ i j).2.2.2⟩,?_⟩
  · intro x hx
    refine ⟨?_,hpos x hx⟩
    exact pos_of_mul_pos_right (hs'.trans_le (hpos x hx).2) hK.le
  obtain ⟨heq,hw'⟩ := nh_graph_common_height hrρ hR hc hc' (fun i j => (hZ i j).1)
  have heq' (x) (hx : x ∈ U) : d*t x = |t x| := by
    rw [(heq x hx).1]
    exact (hd' x hx).1.symm
  filter_upwards [ae_restrict_mem measurableSet_ball,htr d hd heq' Z hw'] with x hx htx
  have hhx : h x = |t x| := congrArg abs (heq x hx).1.symm
  have hdx : D h x = d • D t x := by
    rw [(heq x hx).2]
    exact (hd' x hx).2
  obtain ⟨hg,hB⟩ := nh_graph_height_sign Q E hdx Z
  dsimp only at htx hg hB ⊢
  rw [hB,hg,hhx]
  exact htx

/-- Specialization to the original Euclidean unit chart. -/
theorem nh_trace_graph (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrR : r < R) (hR : R < 1) (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (q : ℝ), F y (q • z) = |q| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hU : ∀ y ∈ Ω, ∀ m : E3, ‖m‖ = 1 →
      ‖D (Function.uncurry F) (y,m)‖ ≤ L ∧ ‖D (D (Function.uncurry F)) (y,m)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,m)‖ ≤ L)
    (hell : ∀ y ∈ Ω, ∀ m : E3, ‖m‖ = 1 → ∀ w, ⟪m,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) m w w)
    (hC : IsCompact C) (hco : Convex ℝ C) (hsub : C ⊆ Ω) :
    ∃ (K Δ : ℝ) (ε : ℝ → ℝ), 0 < K ∧ 0 < Δ ∧ Δ ≤ 1 ∧ K*Δ ≤ 1/2 ∧
      (∀ s, 0 ≤ s → 0 ≤ ε s) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
    ∀ (a n : E3) (τ : ℝ) (I : Plane →ₗᵢ[ℝ] E3) (u v : Plane → ℝ),
      0 < τ → τ ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n,I w⟫ = 0) →
      dt_solution F a n τ I (1/4) u → dt_solution F a n τ I (1/4) v →
      (∀ x ∈ V, a + τ • (I x + u x • n) ∈ C ∧ a + τ • (I x + v x • n) ∈ C) →
      ((∀ x ∈ ball 0 1, u x < v x) ∨ ∀ x ∈ ball 0 1, v x < u x) →
      ∀ s : ℝ, 0 + s • graphNormalHorizontal (D u 0) ∈ ball (0 : Plane) 1 →
      u 0 + s*graphNormalVertical (D u 0) = v (0 + s • graphNormalHorizontal (D u 0)) →
      |s| ≤ Δ → 0 < |s| ∧ ∃ t : Plane → ℝ, t 0 = s ∧ nhCross u v t r R ∧
      let h := fun x => |t x|
      let Q := I.toContinuousLinearMap.adjoint
      let X := fun x => I x + u x • n
      let N := nhGraphNormal I n u
      let E := nhGraphFrame I n u
      let G := fun y w => F (a + τ • y) w
      (∀ x ∈ U, 0 < h x ∧ ContDiffAt ℝ 1 h x ∧ |s| ≤ K*h x) ∧
      nhBound U γ (K*|s|) h ∧ nhBound U γ (K*|s|) (D h) ∧
      MemLp h P μ ∧ lpNorm h P μ ≤ K*|s| ∧
      (∀ i : Fin 2, nhWeakDisk r P (b i) h (fun x => D h x (b i)) ∧
        lpNorm (fun x => D h x (b i)) P μ ≤ K*|s|) ∧
      ∃ W : Fin 2 → Fin 2 → Plane → ℝ,
        (∀ i j, nhWeakDisk r P (b j) (fun x => D h x (b i)) (W i j) ∧ lpNorm (W i j) P μ ≤ K*|s|) ∧
        ∀ᵐ x ∂μ,
          let e := fun i => E i x
          let g := nhChartGradient Q E h x
          let B := nhHessianColumn Q E x (fun i => ⟪g,e i⟫) (nhSlopePartial Q E h W x)
          |joJacobi G (X x,N x) e (fun i => D N x (Q (e i))) (h x) g B| ≤ h x * ε |s| := by
  obtain ⟨K,Δ,ε,hK,hΔ,hΔ',hk,hε,ht,H⟩ := nh_trace_graph_rescaled (F₀ := Function.uncurry F)
    hl hL hr hrR hR hp hγ hγ' hC hco (fun x hx => hf x (hsub hx))
  refine ⟨K,Δ,ε,hK,hΔ,hΔ',hk,hε,ht,?_⟩
  have heq : (fun y w => Function.uncurry F ((0:E3) + (1:ℝ) • y,w)) = F := by
    funext y w
    rw [one_smul,zero_add]
    rfl
  have h := H 0 1 (right_mem_Icc.mpr zero_le_one)
  rw [heq] at h
  intro a n τ I u v hτ hτ' hn hi hu hv hmem
  exact h hh hf hU hell a n τ I u v hτ hτ' hn hi hu hv (by simpa only [one_smul,zero_add] using hmem)

end RemovableSingularityLean.OneSidedCurvature

/-!
## Common trace constants on a normalized coordinate ball

§2. A single closed ball in the original chart
provides the coefficient bounds and the modulus for all the normalized
disks it contains. The two successive scale factors may vary.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology MeasureTheory Bundle Manifold
open RemovableSingularityLean.OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {r R p γ : ℝ} {M : Type*} [EMetricSpace M] [ChartedSpace E3 M] [IsManifold I₃ ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : M => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph M E3} {F₀ : (x : M) → TangentSpace I₃ x → ℝ}
local notation "U" => ball (0 : Plane) r
local notation "μ" => volume.restrict U
local notation "P" => ENNReal.ofReal p

/-- The projection on the normalized graph transports the trace
estimate from Lebesgue measure to induced surface measure and back. -/
theorem nh_graph_image_ae {n : E3} {I : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ}
    (hi : ∀ w, ⟪n,I w⟫ = 0)
    (hu : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (A : E3 → Plane → Prop) :
    let X := fun x => I x + u x • n
    let Q := I.toContinuousLinearMap.adjoint
    (∀ᵐ z ∂(surfaceMeasure E3).restrict (X '' U), A z (Q z)) ↔
      ∀ᵐ x ∂μ, A (X x) x := by
  intro X Q
  obtain ⟨_,hqn,hqi⟩ := nh_graph_projection hi
  have he (x) : Q (X x) = x := by
    unfold X Q
    rw [map_add,hqi,map_smul,hqn,smul_zero,add_zero]
  have hX (x) (hx : x ∈ U) : ContDiffAt ℝ 2 X x :=
    I.toContinuousLinearMap.contDiff.contDiffAt.add ((hu x hx).smul contDiffAt_const)
  have hq (x) (_ : x ∈ U) : Q (X x - 0) = x := by rw [sub_zero,he]
  simpa only [he] using higher_ae_image_iff hX hq (fun z => A z (Q z))

/-- Choose the subchart and all constants before the center c, the
ambient scale ρ and the inner graph scale τ. -/
theorem nh_trace_graph_chart (he : ContMDiffOn I₃ I₃ ∞ φ φ.source)
    (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hF : elliptic_integrand F₀) {x₀ : E3} (hx₀ : x₀ ∈ φ.target)
    (hr : 0 < r) (hrR : r < R) (hR : R < 1) (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ (d K Δ : ℝ) (ε : ℝ → ℝ), 0 < d ∧ closedBall x₀ d ⊆ φ.target ∧
      0 < K ∧ 0 < Δ ∧ Δ ≤ 1 ∧ K*Δ ≤ 1/2 ∧
      (∀ s, 0 ≤ s → 0 ≤ ε s) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
    ∀ c : E3, ∀ ρ ∈ Ioc (0:ℝ) 1, ρ + dist c x₀ ≤ d →
    let F := fun y w => chartIntegrand φ F₀ (c + ρ • y,w)
    ∀ (a n : E3) (τ : ℝ) (I : Plane →ₗᵢ[ℝ] E3) (u v : Plane → ℝ),
      0 < τ → τ ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n,I w⟫ = 0) →
      dt_solution F a n τ I (1/4) u → dt_solution F a n τ I (1/4) v →
      ((∀ x ∈ ball 0 1, u x < v x) ∨ ∀ x ∈ ball 0 1, v x < u x) →
      ∀ s : ℝ, 0 + s • graphNormalHorizontal (D u 0) ∈ ball (0 : Plane) 1 →
      u 0 + s*graphNormalVertical (D u 0) = v (0 + s • graphNormalHorizontal (D u 0)) →
      |s| ≤ Δ → 0 < |s| ∧ ∃ t : Plane → ℝ, t 0 = s ∧ nhCross u v t r R ∧
      let h := fun x => |t x|
      let Q := I.toContinuousLinearMap.adjoint
      let X := fun x => I x + u x • n
      let N := nhGraphNormal I n u
      let E := nhGraphFrame I n u
      let G := fun y w => F (a + τ • y) w
      (∀ x ∈ U, 0 < h x ∧ ContDiffAt ℝ 1 h x ∧ |s| ≤ K*h x) ∧
      nhBound U γ (K*|s|) h ∧ nhBound U γ (K*|s|) (D h) ∧
      MemLp h P μ ∧ lpNorm h P μ ≤ K*|s| ∧
      (∀ i : Fin 2, nhWeakDisk r P (b i) h (fun x => D h x (b i)) ∧
        lpNorm (fun x => D h x (b i)) P μ ≤ K*|s|) ∧
      ∃ W : Fin 2 → Fin 2 → Plane → ℝ,
        (∀ i j, nhWeakDisk r P (b j) (fun x => D h x (b i)) (W i j) ∧ lpNorm (W i j) P μ ≤ K*|s|) ∧
        ∀ᵐ y ∂(surfaceMeasure E3).restrict (X '' U),
          let x := Q y
          let e := fun i => E i x
          let g := nhChartGradient Q E h x
          let B := nhHessianColumn Q E x (fun i => ⟪g,e i⟫) (nhSlopePartial Q E h W x)
          |joJacobi G (y,N x) e (fun i => D N x (Q (e i))) (h x) g B| ≤ h x * ε |s| := by
  obtain ⟨d,hd,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (φ.open_target.mem_nhds hx₀)
  have hk := isCompact_closedBall x₀ d
  obtain ⟨l,hl,hcoeff⟩ := tube_fixed_chart he hs hF hk hsub
  obtain ⟨K,Δ,ε,hK,hΔ,hΔ',hk',hε,ht,H⟩ := nh_trace_graph_rescaled
    (F₀ := chartIntegrand φ F₀) hl (inv_pos.mpr hl) hr hrR hR hp hγ hγ'
    hk (convex_closedBall x₀ d) (fun _ hx _ hz => contDiffAt_chartIntegrand he hs hF (hsub hx) hz)
  refine ⟨d,K,Δ,ε,hd,hsub,hK,hΔ,hΔ',hk',hε,ht,?_⟩
  intro c ρ hρ hc F a n τ I u v hτ hτ' hn hi hu hv
  have hm (y) (hy : y ∈ ball (0:E3) 1) : c + ρ • y ∈ closedBall x₀ d := by
    refine closedBall_subset_closedBall' hc ?_
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hρ.1.le]
    exact mul_le_of_le_one_right hρ.1.le (mem_ball_zero_iff.mp hy).le
  obtain ⟨_,hh,hf,hU,hell⟩ := hcoeff c ρ hρ hm
  intro ho s hz heq hsmall
  obtain ⟨hs',t,ht₀,hc',hpos,hb,hD,hLp,hlp,hw,W,hW,htr⟩ :=
    H c ρ ⟨hρ.1.le,hρ.2⟩ hh hf hU hell a n τ I u v hτ hτ' hn hi hu hv
      (fun x hx => ⟨hm _ (hu.2.2.1 x (ball_subset_ball hR.le hx)),
        hm _ (hv.2.2.1 x (ball_subset_ball hR.le hx))⟩) ho s hz heq hsmall
  refine ⟨hs',t,ht₀,hc',?_⟩
  intro h Q X N E G
  refine ⟨hpos,hb,hD,hLp,hlp,hw,W,hW,?_⟩
  let A := fun y x =>
    let e := fun i => E i x
    let g := nhChartGradient Q E h x
    let B := nhHessianColumn Q E x (fun i => ⟪g,e i⟫) (nhSlopePartial Q E h W x)
    |joJacobi G (y,N x) e (fun i => D N x (Q (e i))) (h x) g B| ≤ h x * ε |s|
  exact (nh_graph_image_ae (r := r) hi
    (fun x hx => hu.1 x (ball_subset_ball (hrR.trans hR).le hx)) A).mpr htr

end RemovableSingularityLean.OneSidedCurvature
