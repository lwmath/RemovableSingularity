/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightProductBound
import RemovableSingularityLean.Weights.BandMargins
import Mathlib.Analysis.Calculus.Deriv.Abs
import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The weak product identity and Jacobi error at each moving hit

§6. For each noncentral hit the lift
and its weak Hessian are fixed before the choice of weight and kernel.
Both the weak identity and the residual use these same columns.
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

theorem band_height_product_hit (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {q : ℝ} (hq : 1 < q) :
    let F := fun y w => chartIntegrand φ G (y,w)
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ c ∈ countDomain S M δ (i+1), ∀ p m s a, bandFrame S M δ i c p m s a →
      ∀ y ∈ s, y ≠ 0 →
      let h := bandHeight p a y
      let d := cappedRadius S (‖c‖ / 100) c / 16384
      0 < d ∧ ∃ (e : E3) (j : Plane →ₗᵢ[ℝ] E3) (u H : Plane → ℝ)
        (W : Fin 2 → Fin 2 → Plane → ℝ),
        ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w) ∧ tubeWallUnit S c e d j u ∧
        u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧
        (∀ x ∈ D, 0 < H x ∧ ContDiffAt ℝ 1 H x) ∧
        (∀ k l, let b := EuclideanSpace.basisFun (Fin 2) ℝ
          MemLp (W k l) (ENNReal.ofReal q) (volume.restrict D) ∧
          ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
            (∫ x in D, ψ x * W k l x) =
              -(∫ x in D, fderiv ℝ ψ x (b l) * fderiv ℝ H x (b k))) ∧
        let Y := fun z => c + d • (j z + u z • e)
        let E := nhGraphFrame j e u
        let Q := j.toContinuousLinearMap.adjoint
        let g := nhChartGradient Q E H
        let B₂ := fun x => d⁻¹ • nhHessianColumn Q E x (fun k => ⟪g x,E k x⟫)
          (nhSlopePartial Q E H W x)
        let ν := fun x => gapBaseNormal S (Y x) (Y x)
        let f := fun x k => E k x
        let A := fun x k => gapTangentialShape S (gapBaseNormal S (Y x)) (Y x) (f x k)
        (∀ᶠ z in 𝓝 (0:Plane), h (Y z) = d * H z) ∧
        (∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᵐ x ∂volume.restrict (ball (0:Plane) r),
          h (Y x) = d * H x ∧
          |bandHeightResidual F (Y x) (ν x) (f x) (A x) h (B₂ x)| ≤
            ε / relativeCurvatureRadius S (Y x)^2) ∧
        ∀ {W₀ : E3 → ℝ}, (∀ z ∈ countDomain S M δ i, 0 < W₀ z) →
        bandRegular E3 S (countDomain S M δ i) W₀ →
        ∀ {κ : ℝ → ℝ}, Continuous κ → Integrable κ → ∀ θ : ℝ, ∀ {t : ℝ}, 0 < t →
        let w := bandLabelAverage s W₀ p m a κ θ t y
        let L := fun x => bandProductTrace F (Y x) (ν x) (f x) (A x) h (w ∘ p) (B₂ x)
        let V := fun x => (w (Y x) / h (Y x)) • bandTangent (ν x) h (Y x)
        ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1/2 ∧
        (∀ x ∈ closedBall (0:Plane) r, p (Y x) = Y x) ∧
        MemLp (fun x => joArea Y x * (L x / ‖Y x‖^2)) (ENNReal.ofReal q)
          (volume.restrict (ball (0:Plane) r)) ∧
        ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball (0:Plane) r →
          IntegrableOn (fun x => joArea Y x * joP F (Y x,ν x) (svGrad Y ψ x) (V x))
            (ball (0:Plane) r) ∧
          (∫ x in ball (0:Plane) r, ψ x * (joArea Y x * (L x / ‖Y x‖^2))) =
            ∫ x in ball (0:Plane) r, joArea Y x * joP F (Y x,ν x) (svGrad Y ψ x) (V x) := by
  intro F δ hd N ε hε
  obtain ⟨_,_,_,_,hband⟩ := tube_band_residual hN hW (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG hk hsub (isCompact_closedBall _ _)
    (convex_closedBall _ _) htarget hq
    (by constructor <;> norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)
  refine (Finset.eventually_all _).mpr ?_
  intro i _
  have hab : (1 / 1000 : ℝ) < 1 / 20 := by norm_num
  filter_upwards [hband hab (hd (i+1)) hfin hs hp hstat hstable 1 ε hε,
    band_length_small (hd (i+1)),hball] with M hm hT hm'
  intro c hx p m s a hf y hy hy0 h d
  have hf' := hf
  obtain ⟨hpx,hpc,hmem,hpid,hdp,hn,hsign,_,ha,heq,hzero,hc,_⟩ := hf'
  have hr : 0 < ‖p c‖ := by rw [hpx]; exact hx.1.2.1
  have hn' := hsign.self_of_nhds
  rw [hpx] at hn'
  have ht := ((ha _).mp hy).1
  obtain ⟨e,hdir,hvec⟩ : ∃ e : E3, (e = m c ∨ e = -m c) ∧
      (|a y c| * ‖p c‖) • e = (a y c * ‖p c‖) • m c := by
    rw [heq y hy]
    rcases lt_or_gt_of_ne hy0 with hneg|hpos
    · exact ⟨-m c,Or.inr rfl,by rw [abs_of_neg hneg,neg_mul,neg_smul,smul_neg,neg_neg]⟩
    exact ⟨m c,Or.inl rfl,by rw [abs_of_pos hpos]⟩
  have he' : e = gapBaseNormal S c c ∨ e = -gapBaseNormal S c c := by
    rcases hn' with h'|h' <;> rcases hdir with he|he <;> simp [h',he]
  have hx' := count_band_subset _ _ hx.1.2
  have hr' : 0 < ‖c‖ := hx.1.2.1
  have hcut := hx.2.resolve_left (by omega)
  have hc' : 0 < bandCutoff (δ (i+1)*M) := Real.exp_pos _
  obtain ⟨ha',_,hhit,_⟩ := hc y hy
  have hl : -Real.log ‖c‖ ≤ 3 * M / 2 := by
    have H' := hx'.2.2
    rw [add_zero] at H'
    exact H'.le
  have hcut' : bandCutoff (δ (i+1)*M)/20 ≤ relativeCurvatureRadius S c :=
    by linarith only [hcut,hc']
  have hwall := hm c hx.1.1 hr' hl hcut' (hm' c hx') e he'
    (|a y c| * ‖p c‖) (mul_pos (abs_pos.mpr ((heq y hy).trans_ne hy0)) hr)
    (by rw [one_mul,hpx,heq y hy]; exact mul_le_mul_of_nonneg_right (ht.trans hT.2) (norm_nonneg _))
    (by rw [hvec]; exact (show c + (a y c * ‖p c‖) • m c ∈ S from by
      simpa only [bandHit,bandPoint,hpx] using hhit.self_of_nhds))
  obtain ⟨hd',j,u,v,H,hunit,hj,hu,hv,hu0,hdu,hv0,_,hgap,hY,_,_,_,_,hL,_,
    hreg,_,_,W,hW',hres⟩ := hwall
  have hH (z) (hz : z ∈ D) := And.intro (hreg z hz).1 (hreg z hz).2.1
  have hw (k l) := And.intro (hW' k l).1 (hW' k l).2.2
  refine ⟨hd',e,j,u,H,W,hunit,hj,hu,hu0,hdu,hH,hw,?_⟩
  intro Y E Q g B₂ ν f A
  have hhit' : bandHit p m a y c ∈ (fun z => c + d • (j z + v z • e)) '' ball 0 1 := by
    refine ⟨0,mem_ball_self zero_lt_one,?_⟩
    change c + d • (j 0 + v 0 • e) = bandHit p m a y c
    rw [map_zero,zero_add,hv0,smul_smul,mul_div_cancel₀ _ hd'.ne',hvec]
    rw [bandHit,bandPoint,hpx]
  have hdiff : ContDiffAt ℝ 1 h c :=
    (ha'.abs ((heq _ hy).trans_ne hy0)).mul (hpc.norm ℝ (norm_pos_iff.mp hr))
  have hg (z) (hz : z ∈ ball (0:Plane) 1) := And.intro (hgap z hz).1 (hgap z hz).2.1
  have hlift (z) (hz : z ∈ D) := And.intro (hreg z hz).1 (hL z hz).2
  have hsame := band_height_graph_germ (H := H) hs hd' hunit hj hu hv hg
    (mem_ball_self (by norm_num)) hY hf hy hhit' hlift
  refine ⟨hsame,band_height_product_bound hd' hunit hj hu hu0 hdiff hsame W ε F ?_,?_⟩
  · filter_upwards [hres] with z hz
    intro x h₁ h₂
    exact (hz.2.2.2.2.2 h h₁ h₂).2.2
  intro W₀ hpos hb κ hκ hint θ t ht'
  have hn₀ : nhGraphNormal j e u 0 ≠ 0 := norm_ne_zero_iff.mp
    ((nh_graph_unit hunit (fun w => (hj _).mpr ⟨w,rfl⟩) u 0).1.trans_ne one_ne_zero)
  have hcφ : c ∈ φ.target := htarget (hsub ((hm' c hx') (mem_closedBall_self
    (show 0 ≤ ‖c‖/20 by positivity))).2)
  exact band_height_product_label (F := F) (H := H) hs hd' hunit hj hu hv hu0 hr' hg
    (chartIntegrand_smul φ hG) (contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hG hcφ hn₀)
    (ENNReal.one_le_ofReal.mpr hq.le) hH hw hlift hf hy hy0 hhit' hpos hb hκ hint θ ht'

end RemovableSingularityLean.Weights
