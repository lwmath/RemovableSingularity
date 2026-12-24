/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightCharts
public import RemovableSingularityLean.Weights.BandSheetBound
public import RemovableSingularityLean.Weights.BandSheetAETrace
import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous Jacobi residuals on the counting domain

§6. For almost every base point the weak
Hessian columns from the fixed lifts can be used simultaneously
for every noncentral label in an arbitrary moving frame.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

theorem band_height_ae (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀) :
    let F := fun y w => chartIntegrand φ G (y,w)
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ᵐ x ∂(surfaceMeasure E3).restrict (countDomain S M δ (i+1)),
        ∀ p n s a, bandFrame S M δ i x p n s a →
        ∃ Z : ℝ → E3 →L[ℝ] E3, ∀ e : Fin 2 → E3, Orthonormal ℝ e →
          (∀ j, ⟪gapBaseNormal S x x,e j⟫ = 0) →
          let ν := gapBaseNormal S x x
          let A := fun j => gapTangentialShape S (gapBaseNormal S x) x (e j)
          ∀ y ∈ s, y ≠ 0 →
            |bandHeightResidual F x ν e A (bandHeight p a y) (fun j => Z y (e j))| ≤
              ε / relativeCurvatureRadius S x ^ 2 := by
  intro F δ hd N ε hε
  obtain ⟨_,_,_,_,h⟩ := band_height_relative hN hW (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG hk hsub (isCompact_closedBall _ _)
    (convex_closedBall _ _) htarget (by norm_num : (1:ℝ) < 2)
    (by constructor <;> norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)
  refine (Finset.eventually_all _).mpr ?_
  intro i _
  have hab : (1 / 1000 : ℝ) < 1 / 20 := by norm_num
  filter_upwards [h hab (hd (i+1)) hfin hs hp hstat hstable 1 ε hε,
    band_length_small (hd (i+1)),hball] with M hm hT hm'
  let R := countDomain S M δ (i+1)
  let pairs : Set (E3 × E3) := {q | q.1 ∈ R ∧
    ∃ p n s a, bandFrame S M δ i q.1 p n s a ∧
      ∃ j ∈ s, j ≠ 0 ∧ bandHit p n a j q.1 = q.2}
  let P := fun x w => ∀ p n s a, bandFrame S M δ i x p n s a →
    ∀ j ∈ s, j ≠ 0 → bandHit p n a j x = w →
      ∃ Z : E3 →L[ℝ] E3, ∀ e : Fin 2 → E3, Orthonormal ℝ e →
      (∀ k, ⟪gapBaseNormal S x x,e k⟫ = 0) →
      let ν := gapBaseNormal S x x
      let A := fun k => gapTangentialShape S (gapBaseNormal S x) x (e k)
      |bandHeightResidual F x ν e A (bandHeight p a j) (fun k => Z (e k))| ≤
        ε / relativeCurvatureRadius S x ^ 2
  suffices hh : ∀ᵐ x ∂(surfaceMeasure E3).restrict R, ∀ w, (x,w) ∈ pairs → P x w by
    filter_upwards [hh,ae_restrict_mem (count_domain_measurable hs hp M δ (i+1))] with x hx hx'
    intro p n s a hf
    have hex (j) (hj : j ∈ s) (hj' : j ≠ 0) :=
      hx _ ⟨hx',p,n,s,a,hf,j,hj,hj',rfl⟩ p n s a hf j hj hj' rfl
    choose! Z hZ using hex
    exact ⟨Z,fun e he' ht j hj hj' => hZ j hj hj' e he' ht⟩
  apply band_height_cover
  rintro x w ⟨hx,p,n,s,a,hf,y,hy,hy0,hyw⟩
  obtain ⟨hpx,hpc,hmem,hpid,hdp,hn,hsign,_,ha,heq,hzero,hc,_⟩ := hf
  have hr : 0 < ‖p x‖ := by rw [hpx]; exact hx.1.2.1
  have hn' := hsign.self_of_nhds
  rw [hpx] at hn'
  have ht := ((ha _).mp hy).1
  obtain ⟨e,he,hvec⟩ : ∃ e : E3, (e = n x ∨ e = -n x) ∧
      (|a y x| * ‖p x‖) • e = (a y x * ‖p x‖) • n x := by
    rw [heq y hy]
    rcases lt_or_gt_of_ne hy0 with hneg|hpos
    · exact ⟨-n x,Or.inr rfl,by rw [abs_of_neg hneg,neg_mul,neg_smul,smul_neg,neg_neg]⟩
    exact ⟨n x,Or.inl rfl,by rw [abs_of_pos hpos]⟩
  have he' : e = gapBaseNormal S x x ∨ e = -gapBaseNormal S x x := by
    rcases hn' with h'|h' <;> rcases he with he|he <;> simp [h',he]
  have hx' := count_band_subset _ _ hx.1.2
  have hr' : 0 < ‖x‖ := hx.1.2.1
  have hs' := cappedRadius_pos hs (by positivity : 0 < ‖x‖ / 100) hx.1.1
  have hcut := hx.2.resolve_left (by omega)
  have hc' : 0 < bandCutoff (δ (i+1)*M) := Real.exp_pos _
  obtain ⟨hu',_,hv,_⟩ := hc y hy
  have hl : -Real.log ‖x‖ ≤ 3 * M / 2 := by
    have H' := hx'.2.2
    rw [add_zero] at H'
    exact H'.le
  have hcut' : bandCutoff (δ (i+1)*M)/20 ≤ relativeCurvatureRadius S x :=
    by linarith only [hcut,hc']
  have hwall := hm x hx.1.1 hr' hl hcut' (hm' x hx') e he'
    (|a y x| * ‖p x‖) (mul_pos (abs_pos.mpr ((heq y hy).trans_ne hy0)) hr)
    (by rw [one_mul,hpx,heq y hy]; exact mul_le_mul_of_nonneg_right (ht.trans hT.2) (norm_nonneg _))
    (by rw [hvec]; exact (show x + (a y x * ‖p x‖) • n x ∈ S from by
      simpa only [bandHit,bandPoint,hpx] using hv.self_of_nhds))
  obtain ⟨hb,j,u,v,H,hunit,hj,hu,hv',hu0,_,hv0,_,_,hg,_,_,_,_,_,_,_,_,_,W₀,_,hres⟩ := hwall
  let b := cappedRadius S (‖x‖ / 100) x / 16384
  let Y := fun z => x + b • (j z + u z • e)
  let W := fun z => x + b • (j z + v z • e)
  have hopen : Y '' D ∈ 𝓝[S] x := by
    have hfoot := (band_graph_foot hb hj hu (mem_ball_self (by norm_num)) hg hpx hmem hdp).2.2
    filter_upwards [hpid,hfoot.filter_mono nhdsWithin_le_nhds] with z hz hz'
    exact ⟨_,hz'.1,hz'.2.symm.trans hz⟩
  have hw : W 0 = w := by
    unfold W
    rw [map_zero,zero_add,hv0,smul_smul,mul_div_cancel₀ _ hb.ne',hvec]
    change bandHit p n a y x = w at hyw
    rw [← hyw,bandHit,bandPoint,hpx]
  have hopen' : W '' ball 0 1 ∈ 𝓝[S] w := by
    rw [← hw]
    exact (hv'.2.2 0 (mem_ball_self zero_lt_one)).2
  obtain ⟨U,ho,hxU,hU⟩ := mem_nhdsWithin.mp hopen
  obtain ⟨V,ho',hwV,hV⟩ := mem_nhdsWithin.mp hopen'
  refine ⟨U,V,ho,ho',hxU,hwV,?_⟩
  rw [Measure.restrict_restrict ho.measurableSet]
  have hsub' : U ∩ R ⊆ Y '' D := fun _ hz => hU ⟨hz.1,hz.2.1.1⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' hres,
    ae_restrict_mem (ho.measurableSet.inter (count_domain_measurable hs hp M δ (i+1)))]
    with z hz hzr
  obtain ⟨_,_,ho₁,ho₂,hh⟩ := hz
  intro w' hw' p' n' s' a' hf' k' hk' hk'' heq'
  have hm' : bandHit p' n' a' k' z ∈ W '' ball 0 1 := by
    apply hV
    exact ⟨heq'.symm ▸ hw',(hf'.2.2.2.2.2.2.2.2.2.2.2.1 _ hk').2.2.1.self_of_nhds⟩
  have hh' := (hh hf' k' hk' hk'' hm').2.2
  let Q := j.toContinuousLinearMap.adjoint
  let q := b⁻¹ • Q (z-x)
  let E := nhGraphFrame j e u
  let f := fun m => E m q
  let g := nhChartGradient Q E H q
  let Z := nhHessianColumn Q E q (fun m => ⟪g,f m⟫) (nhSlopePartial Q E H W₀ q)
  refine ⟨joColumn f (b⁻¹ • Z),?_⟩
  intro e' he₁ he₂
  have ht := band_height_frame (norm_gapBaseNormal hs hzr.2.1.1) ho₁ ho₂ he₁ he₂ F z
    (gapTangentialShape S (gapBaseNormal S z) z) (bandHeight p' a' k') (b⁻¹ • Z)
  exact (congrArg abs ht).symm.trans_le hh'

end RemovableSingularityLean.Weights

/-!
## The edge trace estimate with the height residual discharged

§6. Choose the second derivative columns
before the weight, the kernel scale and the tangent frame.
-/

namespace RemovableSingularityLean.Weights

open InnerProductSpace Set Metric Filter Topology MeasureTheory Bundle Manifold
open LocalGeometry OneSidedCurvature OrderedLine
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Ball₀" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (Ball₀ \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_height_trace (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)

    {B : ℝ} (hB : 0 ≤ B)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) (hκs : Function.support κ ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ κ v) (hone : ∫ v, κ v = 1) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∃ C H K' : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ 0 ≤ K' ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ᵐ x ∂(surfaceMeasure E3).restrict (countDomain S M δ (i+1)),
      ∃ p n s a, bandFrame S M δ i x p n s a ∧
      ∃ D₂ : ℝ → E3 →L[ℝ] E3,
      (∀ e : Fin 2 → E3, Orthonormal ℝ e → (∀ j, ⟪gapBaseNormal S x x,e j⟫ = 0) →
        let D := fun j => gapTangentialShape S (gapBaseNormal S x) x (e j)
        ∀ y ∈ s, y ≠ 0 →
          |bandHeightResidual F x (gapBaseNormal S x x) e D (bandHeight p a y)
            (fun j => D₂ y (e j))| ≤ (ε/2) / relativeCurvatureRadius S x ^ 2) ∧
      ∀ (W : E3 → ℝ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      (∀ z ∈ countDomain S M δ i, 0 < W z) → bandRegular E3 S (countDomain S M δ i) W →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B) →
      ∀ {J : ℝ}, 1 ≤ J →
      let L := δ (i+1)*M
      let g := scaledKernel κ L J
      let T := bandLength L
      let d := relativeCurvatureRadius S x
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let m := fun z => bandMass W (p x) (n x) (a z x)
      let Z := fun y => bandZ S W θ (bandHit p n a y x)
      let P := joP F (x,gapBaseNormal S x x)
      let Q := fun (_ : Bias) (_ y : ℝ) => (toDual ℝ E3).symm (P (Y y))
      let U := ∑ b ∈ switchPairs s 0 T, bandSwitchFactor P Y b * switchRectangle s m g θ b
      (∀ y ∈ s, y ≠ 0 → DifferentiableAt ℝ (bandLabelAverage s W p n a g θ T y) x) ∧
      (0 ≤ U ∧ U ≤ K' / d^2) ∧
      ∀ e : Fin 2 → E3, Orthonormal ℝ e → (∀ j, ⟪gapBaseNormal S x x,e j⟫ = 0) →
      let ν := gapBaseNormal S x x
      let D := fun j => gapTangentialShape S (gapBaseNormal S x) x (e j)
      let c := bandLabelAverage s W p n a g θ T
      let f := bandHeight p a
      let av := fun V : ℝ → ℝ => ∫ u, bandA g θ s 0 (fun y => a y x) m T V u ∂biasMeasure
      let B' := fun y j => D₂ y (e j)
      |(∑ y ∈ s with y ≠ 0, bandProductTrace F x ν e D (f y) (c y) (B' y)) -
          av (fun y => P (Y y) (Y y)) - av (fun _ => 1) * (‖x‖^2 * joQ F (x,ν) e D) +
          edgeAverage s m g θ T Q Z 0 - U| ≤ (C/J + ε)/d^2 +
            (bandExceptional S W θ L J).indicator (fun _ => H/d^2) x := by
  intro F
  obtain ⟨C,H,K',hC,hH,hK',htr⟩ :=
    band_sheet_ae_trace hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
      hB hκ hκs hn hone
  refine ⟨C,H,K',hC,hH,hK',?_⟩
  intro δ hd hstep N ε hε
  have hhalf := half_pos hε
  have hres := band_height_ae hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable hd N hhalf
  filter_upwards [htr hd hstep N hhalf,hres] with M hm hm'
  intro i hi
  filter_upwards [hm i hi,hm' i hi] with x hx hx'
  obtain ⟨p,n,s,a,hf,hw⟩ := hx
  obtain ⟨D₂,hD₂⟩ := hx' p n s a hf
  refine ⟨p,n,s,a,hf,D₂,hD₂,?_⟩
  intro W θ hθ hθ' hpos hreg hb J hJ L g T d Y m Z P Q U
  obtain ⟨hdiff,hU,hedge⟩ := hw W θ hθ hθ' hpos hreg hb hJ
  refine ⟨hdiff,hU,?_⟩
  intro e he' ho
  have h := hedge e he' ho (fun y j => D₂ y (e j)) hhalf.le (hD₂ e he' ho)
  rw [show C/J + ε/2 + ε/2 = C/J + ε by linarith] at h
  exact h

end RemovableSingularityLean.Weights
