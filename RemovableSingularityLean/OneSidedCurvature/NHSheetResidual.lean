/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHSheetEquations
import Mathlib.Tactic.Linarith
import RemovableSingularityLean.OneSidedCurvature.HigherChartTransport

/-!
# Weak and trace estimates on the same tube lift

§2 and §6. A single threshold for the selected normal
lift gives both the weak equation and the almost everywhere trace.
The modulus is nondecreasing so that a uniform upper bound for
the central separation may be used at every level.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "D" => ball (0:Plane) (1 / 2)

theorem nh_modulus_majorant {ε : ℝ → ℝ} (ht : Tendsto ε (𝓝[>] 0) (𝓝 0)) :
    ∃ (d : ℝ) (w₀ : ℝ → ℝ), 0 < d ∧ (∀ s, 0 ≤ w₀ s) ∧ Monotone w₀ ∧ w₀ 0 = 0 ∧
      Tendsto w₀ (𝓝[>] 0) (𝓝 0) ∧ ∀ x ∈ Ioc (0:ℝ) d, ε x ≤ w₀ x := by
  obtain ⟨d,hd,hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (ht.eventually
    (eventually_lt_nhds zero_lt_one))
  let S := fun s => insert 0 {t : ℝ | ∃ x ∈ Ioc 0 d, x ≤ s ∧ t = ε x}
  have hz (s) : (0 : ℝ) ∈ S s := mem_insert _ _
  have hb' (s) : BddAbove (S s) := by
    refine ⟨1,?_⟩
    rintro z (rfl|⟨x,hx,_,rfl⟩)
    · exact zero_le_one
    exact (show ε x < 1 from hb hx).le
  have hp (s) := le_csSup (hb' s) (hz s)
  refine ⟨d,fun s => sSup (S s),hd,hp,?_,?_,?_,
    fun x hx => le_csSup (hb' x) (Or.inr ⟨x,hx,le_rfl,rfl⟩)⟩
  · intro s t hst
    refine csSup_le ⟨0,hz s⟩ ?_
    rintro z (rfl|⟨x,hx,hxs,rfl⟩)
    · exact hp t
    exact le_csSup (hb' t) (Or.inr ⟨x,hx,hxs.trans hst,rfl⟩)
  · refine le_antisymm (csSup_le ⟨0,hz 0⟩ ?_) (hp 0)
    rintro z (rfl|⟨x,hx,hxs,rfl⟩)
    · exact le_rfl
    exact (not_lt.mpr hxs hx.1).elim
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun s => h.trans_le (hp s),?_⟩
  intro b hb₀
  obtain ⟨a,ha,ha'⟩ := exists_between hb₀
  obtain ⟨c,hc,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (ht.eventually (eventually_lt_nhds ha))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc)] with s hs
  refine lt_of_le_of_lt (csSup_le ⟨0,hz s⟩ ?_) ha'
  rintro z (rfl|⟨x,hx,hxs,rfl⟩)
  · exact ha.le
  exact (show ε x < a from h ⟨hx.1,hxs.trans hs.le⟩).le

/-- All conclusions refer to the lift prescribed on the open half disk.
No regularity of its extension to the boundary is required. -/
theorem tube_sheet_trace (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hco : Convex ℝ k) (hsub : k ⊆ φ.target)
    {p γ : ℝ} (hp : 1 < p) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ (C K δ : ℝ) (w₀ : ℝ → ℝ), 0 < C ∧ 0 < K ∧ 0 < δ ∧ K*δ ≤ 1/2 ∧
      (∀ s, 0 ≤ w₀ s) ∧ Monotone w₀ ∧ w₀ 0 = 0 ∧ Tendsto w₀ (𝓝[>] 0) (𝓝 0) ∧
    ∀ {T Ω : Set E3}, embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {c e : E3} {i : Plane →ₗᵢ[ℝ] E3} {a : ℝ} {u v : Plane → ℝ},
    0 < a → 2 * a ≤ 1 → closedBall c (2 * a) ⊆ Ω ∩ k →
    ‖e‖ = 1 → (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) →
    tubeWallUnit T c e a i u → tubeWallUnit T c e a i v →
    u 0 = 0 → v 0 ≤ δ →
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4)) →
    fderiv ℝ u 0 = 0 →
    ∀ H : Plane → ℝ, H 0 = v 0 →
    (∀ x ∈ D,
      let s := H x / ‖e - i (gradient u x)‖
      x - s • gradient u x ∈ ball 0 1 ∧ v (x - s • gradient u x) = u x + s) →
    let X := fun x => i x + u x • e
    let N := nhGraphNormal i e u
    let J := chartScale (chartIntegrand φ G) c a
    nhHeightJacobi J X N H D C ∧
    (∀ x ∈ D, 0 < H x ∧ ContDiffAt ℝ 1 H x ∧ H 0 ≤ K*H x) ∧
    nhBound D γ (K * H 0) H ∧ nhBound D γ (K * H 0) (fderiv ℝ H) ∧
    ∃ W : Fin 2 → Fin 2 → Plane → ℝ,
      (∀ k j,
        let b := EuclideanSpace.basisFun (Fin 2) ℝ
        let μ := volume.restrict D
        MemLp (W k j) (ENNReal.ofReal p) μ ∧ lpNorm (W k j) (ENNReal.ofReal p) μ ≤ K * H 0 ∧
        ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
          (∫ x in D, ψ x * W k j x) =
            -(∫ x in D, fderiv ℝ ψ x (b j) * fderiv ℝ H x (b k))) ∧
      ∀ᵐ x ∂volume.restrict D,
        let Q := i.toContinuousLinearMap.adjoint
        let E := nhGraphFrame i e u
        let f := fun j => E j x
        let g := nhChartGradient Q E H x
        let A := fun j => fderiv ℝ N x (Q (f j))
        let Z := nhHessianColumn Q E x (fun j => ⟪g,f j⟫) (nhSlopePartial Q E H W x)
        |joJacobi (Function.curry J) (X x,N x) f A (H x) g Z / H x| ≤ w₀ (H 0) := by
  obtain ⟨C,d,hC,hd,hweak⟩ := tube_sheet_jacobi he hs hG hk hsub
  obtain ⟨l,hl,hpair⟩ := tube_sheet_pair he hs hG hk hsub
  obtain ⟨K,Δ,ε,hK,hΔ,_,hk',_,ht,htr⟩ := nh_trace_graph_rescaled
    (F₀ := chartIntegrand φ G) hl (inv_pos.mpr hl)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 3/4) (by norm_num)
    hp hγ.1 hγ.2 hk hco (fun _ hx _ hz => contDiffAt_chartIntegrand he hs hG (hsub hx) hz)
  obtain ⟨d',w₀,hd',hw,hm,hz,ht',hw₀⟩ := nh_modulus_majorant ht
  let δ := min (min (1/16) Δ) (min d d')
  have hδ : 0 < δ := lt_min (lt_min (by norm_num) hΔ) (lt_min hd hd')
  have hle : δ ≤ Δ := (min_le_left ..).trans (min_le_right ..)
  refine ⟨C,K,δ,w₀,hC,hK,hδ,(mul_le_mul_of_nonneg_left hle hK.le).trans hk',hw,hm,hz,ht',?_⟩
  intro T Ω hT hpr hstat hstable c e i a u v ha ha' hball hn hi hu hv hu0 hv0 hb hd0 H h0 hH X N J
  obtain ⟨⟨hv₁,hv₂⟩,hv₃⟩ := show (v 0 ≤ 1/16 ∧ v 0 ≤ Δ) ∧ v 0 ≤ min d d' from
    ⟨le_min_iff.mp (hv0.trans (min_le_left ..)),hv0.trans (min_le_right ..)⟩
  obtain ⟨hh,hf,hd,hell,h₁,h₂,hlt⟩ :=
    hpair hT hpr hstat hstable ha ha' hball hn hi hu hv hu0 hv₁ hb
  have hv' : 0 < v 0 := by
    simpa only [hu0] using hlt 0 (mem_ball_self zero_lt_one)
  refine ⟨hweak hT hpr hstat hstable ha ha' hball hn hi hu hv hu0
    (hv₃.trans (min_le_left ..)) hb hd0 H h0 hH,?_⟩
  have hmem := nh_tube_window ha hball
  have hc := htr c (2*a) ⟨(mul_pos zero_lt_two ha).le,ha'⟩ hh hf hd hell 0 e (1/2) i u v
    (by norm_num) (by norm_num) hn (fun z => (hi _).mpr ⟨z,rfl⟩) h₁ h₂
    (fun x hx => ⟨(hmem _ (h₁.2.2.1 x (ball_subset_ball (by norm_num) hx))).2,
      (hmem _ (h₂.2.2.1 x (ball_subset_ball (by norm_num) hx))).2⟩)
    (Or.inl hlt) (v 0) (by simp [hd0,graphNormalHorizontal])
    (by simp [hd0,hu0,graphNormalHorizontal,graphNormalVertical]) (by rwa [abs_of_pos hv'])
  rw [abs_of_pos hv',← h0] at hc
  obtain ⟨_,t,_,hcross,hpos,hb₁,hb₂,_,_,_,W,hW,htrace⟩ := hc
  obtain ⟨heq,hder⟩ := nh_tube_height_eq (H := H) hn hi hv hb hH hcross
  have transport {E : Type} [NormedAddCommGroup E] {f g : Plane → E}
      (hfg : EqOn f g D) (hg : nhBound D γ (K * H 0) g) : nhBound D γ (K * H 0) f := by
    constructor
    · intro x hx
      rw [hfg hx]
      exact hg.1 x hx
    intro x hx y hy
    rw [hfg hx,hfg hy]
    exact hg.2 x hx y hy
  refine ⟨?_,transport heq hb₁,transport hder hb₂,W,?_,?_⟩
  · intro x hx
    obtain ⟨hp',hc',hl'⟩ := hpos x hx
    rw [heq hx]
    exact ⟨hp',hc'.congr_of_eventuallyEq ((isOpen_ball.eventually_mem hx).mono
      (fun _ hy => heq hy)),hl'⟩
  · intro k j b μ
    obtain ⟨⟨_,hLp,hint⟩,hL⟩ := hW k j
    refine ⟨hLp,hL,?_⟩
    intro ψ hψ hcomp hsupp
    rw [hint ψ hψ hcomp hsupp]
    apply congrArg Neg.neg
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [hder hx]
  have hw₀' : ε (H 0) ≤ w₀ (H 0) := by
    rw [h0]
    exact hw₀ _ ⟨hv',hv₃.trans (min_le_right ..)⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,htrace] with x hx htx
  intro Q E f g A Z
  have hp' : 0 < H x := by rw [heq hx]; exact (hpos x hx).1
  rw [abs_div,abs_of_pos hp',div_le_iff₀ hp',mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw₀' hp'.le)
  have he' : Function.curry J =
      fun y w => chartIntegrand φ G (c+(2*a) • (0+(1/2:ℝ) • y),w) := by
    exact congrArg Function.curry (nh_tube_scale (chartIntegrand φ G) c a).symm
  have hslope : nhSlopePartial Q E H W x = nhSlopePartial Q E (fun y => |t y|) W x := by
    funext j k
    simp only [nhSlopePartial,hder hx]
  simp only [he',Z,g,nhChartGradient,hslope,heq hx,hder hx]
  exact htx

end RemovableSingularityLean.OneSidedCurvature

/-!
## The relative residual on the physical sheet

§6. Transport the null set to the physical
base sheet. Every differentiable representative of the normal lift
has the same tangent derivative on that sheet.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open RemovableSingularityLean.OneSidedCurvature

open InnerProductSpace Bundle Set Metric Filter Manifold MeasureTheory RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "D" => ball (0:Plane) (1 / 2)

/-- The physical contraction uses the same matrix of weak second
derivatives as the normalized estimate. -/
theorem tube_sheet_residual (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hco : Convex ℝ k) (hsub : k ⊆ φ.target)
    {p γ : ℝ} (hp : 1 < p) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ (C K δ : ℝ) (w₀ : ℝ → ℝ), 0 < C ∧ 0 < K ∧ 0 < δ ∧ K*δ ≤ 1/2 ∧
      (∀ s, 0 ≤ w₀ s) ∧ Monotone w₀ ∧ w₀ 0 = 0 ∧ Tendsto w₀ (𝓝[>] 0) (𝓝 0) ∧
    ∀ {T Ω : Set E3}, embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {c e : E3} {i : Plane →ₗᵢ[ℝ] E3} {a : ℝ} {u v : Plane → ℝ},
    0 < a → 2 * a ≤ 1 → closedBall c (2 * a) ⊆ Ω ∩ k →
    ‖e‖ = 1 → (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) →
    tubeWallUnit T c e a i u → tubeWallUnit T c e a i v →
    u 0 = 0 → v 0 ≤ δ →
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4)) →
    fderiv ℝ u 0 = 0 →
    ∀ H : Plane → ℝ, H 0 = v 0 →
    (∀ x ∈ D,
      let s := H x / ‖e - i (gradient u x)‖
      x - s • gradient u x ∈ ball 0 1 ∧ v (x - s • gradient u x) = u x + s) →
    let X := fun x => i x + u x • e
    let N := nhGraphNormal i e u
    let J := chartScale (chartIntegrand φ G) c a
    nhHeightJacobi J X N H D C ∧
    (∀ x ∈ D, 0 < H x ∧ ContDiffAt ℝ 1 H x ∧ H 0 ≤ K*H x) ∧
    nhBound D γ (K * H 0) H ∧ nhBound D γ (K * H 0) (fderiv ℝ H) ∧
    ∃ W : Fin 2 → Fin 2 → Plane → ℝ,
      (∀ k j,
        let b := EuclideanSpace.basisFun (Fin 2) ℝ
        let μ := volume.restrict D
        MemLp (W k j) (ENNReal.ofReal p) μ ∧ lpNorm (W k j) (ENNReal.ofReal p) μ ≤ K * H 0 ∧
        ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
          (∫ x in D, ψ x * W k j x) =
            -(∫ x in D, fderiv ℝ ψ x (b j) * fderiv ℝ H x (b k))) ∧
      let Y := fun x => c + a • X x
      let F := fun y w => chartIntegrand φ G (y,w)
      ∀ᵐ y ∂(surfaceMeasure E3).restrict (Y '' D),
        let Q := i.toContinuousLinearMap.adjoint
        let x := a⁻¹ • Q (y-c)
        let E := nhGraphFrame i e u
        let f := fun j => E j x
        let g := nhChartGradient Q E H x
        let A := fun j => fderiv ℝ N x (Q (f j))
        let Z := nhHessianColumn Q E x (fun j => ⟪g,f j⟫) (nhSlopePartial Q E H W x)
        x ∈ D ∧ Y x = y ∧
        |‖y‖^2 * joJacobi F (y,N x) f (a⁻¹ • A) (a*H x) g (a⁻¹ • Z) / (a*H x)| ≤
          (‖y‖/a)^2 * w₀ (H 0) ∧
        ∀ h : E3 → ℝ, DifferentiableAt ℝ h y → (∀ᶠ z in 𝓝 x, h (Y z) = a * H z) →
          h y = a * H x ∧ svProj (N x) ((toDual ℝ E3).symm (fderiv ℝ h y)) = g := by
  obtain ⟨C,K,δ,w₀,hC,hK,hδ,hKδ,hw,hm,hz,ht,htrace⟩ := tube_sheet_trace he hs hG hk hco hsub hp hγ
  refine ⟨C,K,δ,w₀,hC,hK,hδ,hKδ,hw,hm,hz,ht,?_⟩
  intro T Ω hT hpr hstat hstable c e i a u v ha ha' hball hn hi hu hv hu0 hv0 hb hd0 H h0 hH X N J
  obtain ⟨hweak,hpos,hb₁,hb₂,W,hW,htr⟩ := htrace hT hpr hstat hstable ha ha' hball
    hn hi hu hv hu0 hv0 hb hd0 H h0 hH
  refine ⟨hweak,hpos,hb₁,hb₂,W,hW,?_⟩
  intro Y F
  let Q := i.toContinuousLinearMap.adjoint
  have hh (w) : ⟪e,i w⟫ = 0 := (hi _).mpr ⟨w,rfl⟩
  have huc (x) (hx : x ∈ D) := hu.1 x (ball_subset_ball (by norm_num) hx)
  have hc (x) (hx : x ∈ D) : ContDiffAt ℝ 2 Y x :=
    contDiffAt_const.add ((contDiffAt_const (c := a)).smul (nh_graph_diff hn hh (huc x hx)).1)
  obtain ⟨_,hqn,hqi⟩ := nh_graph_projection hh
  have hq (x) (_ : x ∈ D) : (a⁻¹ • Q) (Y x - c) = x := by
    unfold Y X Q
    rw [smul_apply,add_sub_cancel_left,map_smul,inv_smul_smul₀ ha.ne',map_add,hqi,
      map_smul,hqn,smul_zero,add_zero]
  have hmem (x) (hx : x ∈ D) : Y x ∈ k := by
    have hX := ((tube_fixed_section ha hn hi hu (by simp [hu0])
      (fun z hz => (hb z hz).1.trans (by norm_num))).1 x (ball_subset_ball (by norm_num) hx)).1.2
    have hn' : ‖X x‖ < 1 := mem_ball_zero_iff.mp hX
    apply (hball _).2
    unfold Y
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_of_le_one_right ha.le hn'.le).trans (by linarith)
  apply (higher_ae_image_iff hc hq _).mpr
  filter_upwards [ae_restrict_mem measurableSet_ball,htr] with x hx hres
  have hqx : a⁻¹ • i.toContinuousLinearMap.adjoint (Y x-c) = x := hq x hx
  simp only [hqx]
  refine ⟨hx,trivial,?_,?_⟩
  · have hN : N x ≠ 0 := norm_ne_zero_iff.mp ((nh_graph_unit hn hh u x).1.trans_ne one_ne_zero)
    have hg : ContDiffAt ℝ 3 (Function.uncurry F) (c+a • X x,N x) :=
      contDiffAt_chartIntegrand he hs hG (hsub (hmem x hx)) hN
    rw [nh_height_rescale ha hg,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hres (sq_nonneg _)
  intro h hh' heq
  exact ⟨heq.self_of_nhds,nh_sheet_tangent (c := c) ha hn hh (huc x hx)
    (hpos x hx).2.1 hh' heq⟩

end RemovableSingularityLean.OneSidedCurvature
