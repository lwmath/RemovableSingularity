/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHBandResidual
public import RemovableSingularityLean.Weights.BandProductTrace
public import RemovableSingularityLean.Weights.BandGraphLanding
public import RemovableSingularityLean.LocalGeometry.JOShape
import RemovableSingularityLean.LocalGeometry.JOTranslateTrace
import Mathlib.Topology.Compactness.Lindelof

/-!
# Jacobi residuals of the moving band heights

§6. A moving normal hit on the target
sheet agrees with the selected lift on a neighborhood in the base.
The exceptional null set is chosen before the moving frame and label.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open InnerProductSpace NormedSpace
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

variable {T : Set E3} {c e y : E3} {i : Plane →ₗᵢ[ℝ] E3}
  {u v H : Plane → ℝ} {s : ℝ} {x : Plane}

/-- The selected lift agrees locally with every moving height whose
hit belongs to this target graph. -/
theorem band_height_graph_germ (hT : embedded_surface T) (hs : 0 < s) (he : ‖e‖ = 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e s i u) (hv : tubeWallUnit T c e s i v)
    (hd : ∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1/32 ∧ ‖fderiv ℝ v z‖ ≤ 1/12)
    (hx : x ∈ D) (hxy : c + s • (i x + u x • e) = y)
    {M : ℝ} {δ : ℕ → ℝ} {l : ℕ} {p n : E3 → E3} {S : Finset ℝ} {a : ℝ → E3 → ℝ}
    (hf : bandFrame T M δ l y p n S a) {j : ℝ} (hj : j ∈ S)
    (hhit : bandHit p n a j y ∈ (fun w => c + s • (i w + v w • e)) '' ball 0 1)
    (hl : ∀ z ∈ D,
      let Y := c + s • (i z + u z • e)
      let N := nhGraphNormal i e u z
      0 < H z ∧ (N = gapBaseNormal T Y Y ∨ N = -gapBaseNormal T Y Y) ∧
        Y + (s * H z) • N ∈ (fun w => c + s • (i w + v w • e)) '' ball 0 1) :
    let Y := fun z => c + s • (i z + u z • e)
    ∀ᶠ z in 𝓝 x, bandHeight p a j (Y z) = s * H z := by
  intro Y
  obtain ⟨_,_,_,hp,_,_,hsign,_,_,_,_,hall,_⟩ := hf
  obtain ⟨_,hc,hm,_⟩ := hall j hj
  let V := fun w => c + s • (i w + v w • e)
  have hopen : V '' ball 0 1 ∈ 𝓝[T] (bandHit p n a j y) := by
    obtain ⟨w,hw,hv'⟩ := hhit
    rw [← hv']
    exact (hv.2.2 w hw).2
  have hh : Tendsto (bandHit p n a j) (𝓝 y) (𝓝[T] (bandHit p n a j y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.tendsto,hm⟩
  have hY : ContinuousAt Y x := continuousAt_const.add
    ((continuousAt_const (y := s)).smul (i.continuous.continuousAt.add
      ((hu.1 x (ball_subset_ball (by norm_num) hx)).continuousAt.smul continuousAt_const)))
  have ht : Tendsto Y (𝓝 x) (𝓝 y) := by rw [← hxy]; exact hY.tendsto
  have hsub : ∀ᶠ z in 𝓝 x, Y z ∈ T := (isOpen_ball.eventually_mem hx).mono
    fun z hz => (hu.2.2 z (ball_subset_ball (by norm_num) hz)).1
  have ht' : Tendsto Y (𝓝 x) (𝓝[T] y) := tendsto_nhdsWithin_iff.mpr ⟨ht,hsub⟩
  filter_upwards [isOpen_ball.eventually_mem hx,ht'.eventually hp,ht.eventually hsign,
    ht (hh hopen),hsub] with z hz hp' hsign' hhit' hmem
  change bandPoint (p (Y z)) (n (Y z)) (a j (Y z)) ∈ V '' ball 0 1 at hhit'
  rw [hp'] at hhit' hsign'
  have hn : ‖n (Y z)‖ = 1 := by
    have hu' := norm_gapBaseNormal hT hmem
    rcases hsign' with h|h <;> simpa only [h,norm_neg] using hu'
  have hw : ‖gradient u z‖ ≤ 1 := by
    rw [gradient,(toDual ℝ Plane).symm.norm_map]
    exact (hd z (ball_subset_ball (by norm_num) hz)).1.trans (by norm_num)
  have hn' : nhGraphNormal i e u z = normalize (e - i (gradient u z)) := by
    have hc' := (tube_fixed_components he hi u z 1).2
    rw [one_mul,one_div] at hc'
    rw [nh_graph_normal,hc']
    rfl
  have hl' := hl z hz
  dsimp only at hl'
  rw [hn'] at hl'
  unfold bandHeight
  rw [hp']
  exact (band_graph_landing hs he hi hv (fun w h => (hd w h).2) hw
    (mul_pos hs hl'.1) hn hsign' hl'.2.1 hhit' hl'.2.2).2

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

/-- The fixed lift supplies a weak Hessian and a relative trace
estimate for every moving hit in its target graph. -/
theorem band_height_relative (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) {U : Set E3}
    (hsub : k ⊆ U) (hu' : IsCompact U) (hco : Convex ℝ U) (hchart : U ⊆ φ.target)
    {p γ : ℝ} (hp : 1 < p) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ {a b δ : ℝ}, a < b → 0 < δ →
    ∀ {T Ω : Set E3}, (surfaceMeasure E3) (T ∩ k) < ⊤ → embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop,
    let M' := δ * M
    ∀ c ∈ T, let R := ‖c‖
    0 < R → -Real.log R ≤ 3 * M / 2 →
    let ρ := cappedRadius T (R / 100) c
    Real.exp (-a * M') / 20 ≤ ρ / R →
    closedBall c (R / 20) ⊆ Ω ∩ k →
    ∀ e : E3, e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c →
    ∀ t : ℝ, 0 < t → t ≤ C₀ * Real.sqrt (Real.exp (-a * M') * Real.exp (-b * M')) * R →
    c + t • e ∈ T →
    let s := ρ / 16384
    0 < s ∧ ∃ (i : Plane →ₗᵢ[ℝ] E3) (u v H : Plane → ℝ),
      ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) ∧
      tubeWallUnit T c e s i u ∧ tubeWallUnit T c e s i v ∧
      u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧ v 0 = t/s ∧ H 0 = t/s ∧
      (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
        v z - u z ∈ Ioc (0:ℝ) (1 / 4)) ∧
      let X := fun x => i x + u x • e
      let N := nhGraphNormal i e u
      let Y := fun x => c + s • X x
      let L := fun x => Y x + (s * H x) • N x
      Y 0 = c ∧ L 0 = c + t • e ∧
      (∀ y : E3, intrinsicEDist T c y < ENNReal.ofReal (s/2) → y ∈ Y '' D) ∧
      (∀ y : E3, intrinsicEDist T (c+t • e) y < ENNReal.ofReal (s/8) → y ∈ L '' D) ∧
      InjOn L D ∧ (∀ x ∈ D, L x ∈ T ∧
        (N x = gapBaseNormal T (Y x) (Y x) ∨ N x = -gapBaseNormal T (Y x) (Y x)) ∧
        ∃ w ∈ ball 0 1, c + s • (i w + v w • e) = L x) ∧
      let J := chartScale (chartIntegrand φ G) c s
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
        let F := fun y w => chartIntegrand φ G (y,w)
        ∀ᵐ y ∂(surfaceMeasure E3).restrict (Y '' D),
          let Q := i.toContinuousLinearMap.adjoint
          let x := s⁻¹ • Q (y-c)
          let E := nhGraphFrame i e u
          let f := fun j => E j x
          let g := nhChartGradient Q E H x
          let ν := gapBaseNormal T y y
          let A := fun j => gapTangentialShape T (gapBaseNormal T y) y (f j)
          let Z := nhHessianColumn Q E x (fun j => ⟪g,f j⟫) (nhSlopePartial Q E H W x)
          x ∈ D ∧ Y x = y ∧ Orthonormal ℝ f ∧ (∀ j, ⟪ν,f j⟫ = 0) ∧
          ∀ {M₁ : ℝ} {δ₁ : ℕ → ℝ} {l : ℕ} {P n : E3 → E3} {S : Finset ℝ} {r : ℝ → E3 → ℝ},
            bandFrame T M₁ δ₁ l y P n S r → ∀ j ∈ S, j ≠ 0 →
            bandHit P n r j y ∈ (fun w => c + s • (i w + v w • e)) '' ball 0 1 →
            bandHeight P r j y = s * H x ∧ bandTangent ν (bandHeight P r j) y = g ∧
              |bandHeightResidual F y ν f A (bandHeight P r j) (s⁻¹ • Z)| ≤
                ε / relativeCurvatureRadius T y ^ 2 := by
  obtain ⟨C,K,hC,hK,h⟩ := tube_band_residual hN hW he hs hG hk hsub hu' hco hchart hp hγ
  refine ⟨C,K,hC,hK,?_⟩
  intro a b δ hab hδ T Ω hfin hT hpr hstat hstable C₀ ε hε
  filter_upwards [h hab hδ hfin hT hpr hstat hstable C₀ ε hε] with M hM
  intro M' c hc R hR hlog ρ hσ hball e he' t ht₀ ht' hmem s
  obtain ⟨hs',i,u,v,H,hn,hi,hu,hv,hu0,hd0,hv0,hH0,hgap,hY,hL,hcov,hcov',hinj,hl,
    hweak,hreg,hb,hb',W,hZ,hres⟩ := hM c hc hR hlog hσ hball e he' t ht₀ ht' hmem
  refine ⟨hs',i,u,v,H,hn,hi,hu,hv,hu0,hd0,hv0,hH0,hgap,hY,hL,hcov,hcov',hinj,hl,
    hweak,hreg,hb,hb',W,hZ,?_⟩
  intro F
  filter_upwards [hres] with y hy
  intro Q x E f g ν A Z
  obtain ⟨hx,hxy,horth,hperp,_,hgrad⟩ := hy
  refine ⟨hx,hxy,horth,hperp,?_⟩
  intro M₁ δ₁ l P n S r hf j hj hj' hhit
  have heq := band_height_graph_germ (H := H) hT hs' hn hi hu hv
    (fun z hz => ⟨(hgap z hz).1,(hgap z hz).2.1⟩) hx hxy hf hj hhit
    (fun z hz => ⟨(hreg z hz).1,(hl z hz).2⟩)
  have heq' : bandHeight P r j y = s * H x := by
    exact (congrArg (bandHeight P r j) hxy.symm).trans heq.self_of_nhds
  have hy' : 0 < ‖y‖ := by
    have hpos : 0 < |r j y| * ‖P y‖ := by
      change 0 < bandHeight P r j y
      rw [heq']
      exact mul_pos hs' (hreg x hx).1
    rw [hf.1] at hpos
    exact pos_of_mul_pos_right hpos (abs_nonneg _)
  exact hgrad _ (band_height_tangent hf hy' hj hj' ν).2.1 heq

end RemovableSingularityLean.Weights

/-!
## Changing the tangent frame and choosing a common null set

§6. The Hessian supplied by each graph acts
on the tangent plane. Its columns in a different frame give the
same contraction. A countable cover in the space of pairs removes
the dependence of the null set on the base and the hit.
-/

namespace RemovableSingularityLean.Weights

open Set Filter Topology MeasureTheory LocalGeometry ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "P₂" => E3 →L[ℝ] E3 →L[ℝ] ℝ

private theorem band_height_frame_jacobi {n : E3} {e f : Fin 2 → E3}
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hf : Orthonormal ℝ f) (ht' : ∀ i, ⟪n,f i⟫ = 0)
    (F : E3 → E3 → ℝ) (x : E3) (A B : E3 →L[ℝ] E3) (h : ℝ) (g : E3) :
    joJacobi F (x,n) e (fun j => A (e j)) h g (fun j => B (e j)) =
      joJacobi F (x,n) f (fun j => A (f j)) h g (fun j => B (f j)) := by
  let L := (D (joP F) (x,n)).comp ((ContinuousLinearMap.id ℝ E3).prod A)
  let Q : P₂ := (compL ℝ E3 (E3 →L[ℝ] ℝ) ℝ (apply ℝ ℝ g)).comp L
  have hd := orthonormal_iff_ite.mp he
  have hd₁ : (∑ j, D (joP F) (x,n) (e j,A (e j)) (e j) g) =
      ∑ j, D (joP F) (x,n) (f j,A (f j)) (f j) g :=
    jo_dual_trace hn ht ht hd hf ht' Q
  have hd₂ := jo_dual_shape hn ht ht hd hf ht' (joP F (x,n)) B
  have hq₁ := jo_dual_shape hn ht ht hd hf ht' ((joP F (x,n)).comp A) A
  have hq₂ := jo_dual_shape hn ht ht hd hf ht' (D (joP F) (x,n) (n,0)) A
  simp only [ContinuousLinearMap.comp_apply] at hq₁
  simp only [joJacobi,joDiv,joQ,joR,hd₁,hd₂,hq₁,hq₂]

theorem band_height_frame {n : E3} {e f : Fin 2 → E3}
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hf : Orthonormal ℝ f) (ht' : ∀ i, ⟪n,f i⟫ = 0)
    (F : E3 → E3 → ℝ) (x : E3) (A : E3 →L[ℝ] E3) (h : E3 → ℝ) (Z : Fin 2 → E3) :
    bandHeightResidual F x n e (fun j => A (e j)) h Z =
      bandHeightResidual F x n f (fun j => A (f j)) h (fun j => joColumn e Z (f j)) := by
  have hJ := band_height_frame_jacobi hn he ht hf ht' F x A (joColumn e Z)
    (h x) (bandTangent n h x)
  simp only [jo_column_frame he] at hJ
  unfold bandHeightResidual
  rw [hJ]

theorem band_height_cover {R : Set (E3 × E3)} {μ : Measure E3} {P : E3 → E3 → Prop}
    (hloc : ∀ x y, (x,y) ∈ R → ∃ U V : Set E3, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      ∀ᵐ z ∂μ.restrict U, ∀ w ∈ V, P z w) :
    ∀ᵐ x ∂μ, ∀ y, (x,y) ∈ R → P x y := by
  choose U V hu hv hx hy h using (fun p : R => hloc p.val.1 p.val.2 p.property)
  obtain ⟨I,hI,hcov⟩ := (HereditarilyLindelofSpace.isLindelof R).elim_countable_subcover
    (fun p => U p ×ˢ V p) (fun p => (hu p).prod (hv p))
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hx _,hy _⟩)
  let : Countable I := hI.to_subtype
  have h' : ∀ᵐ z ∂μ, ∀ p : I, z ∈ U p.val → ∀ w ∈ V p.val, P z w :=
    ae_all_iff.mpr fun p => (ae_restrict_iff' (hu p.val).measurableSet).mp (h p.val)
  filter_upwards [h'] with z hz
  intro w hw
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hcov hw)
  obtain ⟨hi,hzw⟩ := mem_iUnion.mp hp
  exact hz ⟨p,hi⟩ hzw.1 w hzw.2

end RemovableSingularityLean.Weights
