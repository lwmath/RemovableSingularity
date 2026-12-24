/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVLipBase
public import RemovableSingularityLean.OneSidedCurvature.HigherDivUnique
import RemovableSingularityLean.OneSidedCurvature.HigherChartTest
import RemovableSingularityLean.OneSidedCurvature.HigherChartArea
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import RemovableSingularityLean.LocalGeometry.TangentInverse
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
public import RemovableSingularityLean.Weights.BandHeightProductHit
import RemovableSingularityLean.OneSidedCurvature.NHSheetOrientation
import RemovableSingularityLean.OneSidedCurvature.HigherChartTransport
import Mathlib.Tactic.Ring

/-!
# Testing one weighted height on the surface

§6. The chart determinant and the normalization of plane
measure multiply both sides of the weak equation by the same factor.
The negative flux represents the divergence with the sign used in the paper.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "B" => ball (0:Plane)
local notation "μ" => surfaceMeasure E3

variable {F : E3 → E3 → ℝ} {S O : Set E3} {c : E3} {Y : Plane → E3}
  {Q : E3 →L[ℝ] Plane} {r R : ℝ} {f : E3 → ℝ} {V : E3 → E3}

private theorem band_height_surface_grad {x : Plane} {φ : Plane → ℝ} {ψ : E3 → ℝ}
    (hs : embedded_surface S) (hc : ContDiffAt ℝ 2 Y x) (hi : Function.Injective (D Y x))
    (hm : ∀ᶠ z in 𝓝 x, Y z ∈ S) (hψ : DifferentiableAt ℝ ψ (Y x))
    (he : φ =ᶠ[𝓝 x] ψ ∘ Y) : svGrad Y φ x = gapBaseGradient S ψ (Y x) := by
  let n := gapBaseNormal S (Y x) (Y x)
  have hn : ‖n‖ = 1 := norm_gapBaseNormal hs hm.self_of_nhds
  obtain ⟨g,hg,hg'⟩ := exists_tangent_equation hs hm.self_of_nhds
  have hd := hc.differentiableAt (by decide)
  have ht (i : Fin 2) : ⟪n,D Y x (b i)⟫ = 0 := by
    unfold n
    rw [hg']
    exact tangent_normal_deriv_zero hg hd hm _
  obtain ⟨_,hy,hd'⟩ := jo_dual hc hi ht
  have hswap (i j) : ⟪D Y x (b i),joDual Y j x⟫ = if i = j then 1 else 0 := by
    rw [real_inner_comm]
    simpa only [eq_comm] using hd' j i
  have hG : ⟪n,gapBaseGradient S ψ (Y x)⟫ = 0 := by
    rw [gapBaseGradient,NormedSpace.normalize_eq_self_of_norm_eq_one hn]
    exact tube_proj_tangent hn (gradientWithin ψ S (Y x))
  have h := jo_dual_expand hn hy ht hswap (gapBaseGradient S ψ (Y x))
  rw [hG,zero_smul,sub_zero] at h
  have hD (i) : D φ x (b i) = ⟪D Y x (b i),gapBaseGradient S ψ (Y x)⟫ :=
    (higher_chart_deriv hs hd hm hψ he _).trans (real_inner_comm _ _)
  simpa only [svGrad,hD] using h

/-- The negative flux in the weak equation with the anisotropic Hessian
acting on the gradient of the test in its first slot. -/
@[expose] noncomputable def bandHeightFlux (F : E3 → E3 → ℝ) (S : Set E3)
    (V : E3 → E3) (z : E3) : E3 :=
  -(toDual ℝ E3).symm ((joP F (z,gapBaseNormal S z z)).flip (V z))

theorem band_height_surface_test (hs : embedded_surface S) (hr : r < R)
    (hc : ∀ x ∈ B R, ContDiffAt ℝ 2 Y x) (hm : ∀ x ∈ B R, Y x ∈ S)
    (hq : ∀ x ∈ B R, Q (Y x - c) = x) (ho : S ∩ O ⊆ Y '' B r)
    (hl : IntegrableOn (fun x => joArea Y x * f (Y x)) (B r))
    (ht : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      let P := fun x => joP F (Y x,gapBaseNormal S (Y x) (Y x))
      IntegrableOn (fun x => joArea Y x * P x (svGrad Y ψ x) (V (Y x))) (B r) ∧
      (∫ x in B r, ψ x * (joArea Y x * f (Y x))) =
        ∫ x in B r, joArea Y x * P x (svGrad Y ψ x) (V (Y x))) :
    IntegrableOn f (S ∩ O) μ ∧ higherLocalTest S O 1 f 0 (bandHeightFlux F S V) 0 := by
  have hsub : B r ⊆ B R := ball_subset_ball hr.le
  let J := fun x => (joArea Y x)⁻¹
  have hi (x) (hx : x ∈ B r) : Function.Injective (D Y x) :=
    Function.LeftInverse.injective (higher_projection_deriv hc hq x (hsub hx))
  have hJ (x) (hx : x ∈ B r) : J x * joArea Y x = 1 := inv_mul_cancel₀ (gapJac_pos (hi x hx)).ne'
  have hc' (x) (hx : x ∈ B r) := hc x (hsub hx)
  have hq' (x) (hx : x ∈ B r) := hq x (hsub hx)
  constructor
  · apply IntegrableOn.mono_set _ ho
    apply (higher_area_disk hc' hq' hJ f).1.mpr
    simpa only [J,div_inv_eq_mul,mul_comm] using hl
  intro ψ hψ hsup
  have hU : tsupport ψ ∩ S ⊆ Y '' B r := fun _ hz => ho ⟨hz.2,hsup hz.1⟩
  obtain ⟨φ,hφ,hk,ht',he⟩ := higher_chart_cutoff hr hc hm hq hψ hU
  obtain ⟨hv,heq⟩ := ht φ hφ hk ht'
  let d := higherTestDensity S 1 f 0 (bandHeightFlux F S V) 0 ψ
  let P := fun x => joP F (Y x,gapBaseNormal S (Y x) (Y x))
  let a := fun x => φ x * (joArea Y x * f (Y x))
  let b₀ := fun x => joArea Y x * P x (svGrad Y φ x) (V (Y x))
  have ha : IntegrableOn a (B r) := IntegrableOn.continuousOn_mul_of_subset
    hφ.continuous.continuousOn hl (isCompact_closedBall _ _) measurableSet_ball ball_subset_closedBall
  have hb : IntegrableOn b₀ (B r) := hv
  obtain ⟨hI,_,hA⟩ := higher_area_supported hs (fun x hx => hm x (hsub hx)) hc' hq' hJ d
    (fun z hz hh => higher_test_vanish fun hu => hh (hU ⟨hu,hz⟩))
  have hD : EqOn (fun x => d (Y x) / J x) (fun x => a x - b₀ x) (B r) := by
    intro x hx
    have hx' := hsub hx
    have hv' : φ x = ψ (Y x) := (he x hx').self_of_nhds
    have hg := band_height_surface_grad hs (hc x hx') (hi x hx)
      ((isOpen_ball.eventually_mem hx').mono hm) (hψ.differentiable one_ne_zero _) (he x hx')
    simp only [d,higherTestDensity,bandHeightFlux,J,a,b₀,P,Real.rpow_zero,one_mul,zero_mul,
      zero_smul,zero_add,inner_neg_left,toDual_symm_apply,ContinuousLinearMap.flip_apply,
      div_inv_eq_mul,hg,hv']
    ring
  refine ⟨hI.mpr ((integrableOn_congr_fun hD measurableSet_ball).mpr (ha.sub hb)),?_⟩
  change (∫ z in S, d z ∂μ) = 0
  have heq' : (∫ x in B r, a x) = ∫ x in B r, b₀ x := heq
  rw [hA,setIntegral_congr_fun measurableSet_ball hD,integral_sub ha hb,heq',sub_self,mul_zero]

end RemovableSingularityLean.Weights

/-!
# The negative divergence of one moving label on the surface

§6. For each label, the frame and the columns
of the weak Hessian are chosen before the weight. The same columns
occur in the residual and in the scalar density for ambient tests.
-/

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

/-- The contribution to minus the divergence of a weighted logarithmic
height. Its integral uses the original surface area measure. -/
@[expose] noncomputable def bandHeightDensity (F : E3 → E3 → ℝ) (S : Set E3)
    (h w : E3 → ℝ) (E Z : E3 → Fin 2 → E3) (z : E3) : ℝ :=
  let n := gapBaseNormal S z z
  let A := fun k => gapTangentialShape S (gapBaseNormal S z) z (E z k)
  bandProductTrace F z n (E z) A h w (Z z) / ‖z‖^2

/-- The weight multiplies the tangential logarithmic gradient. -/
@[expose] noncomputable def bandHeightField (S : Set E3) (h w : E3 → ℝ) (z : E3) : E3 :=
  (w z / h z) • bandTangent (gapBaseNormal S z z) h z

theorem band_height_surface_hit (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
      ∀ c ∈ countDomain S M δ (i+1), ∀ p m s a, bandFrame S M δ i c p m s a →
      ∀ y ∈ s, y ≠ 0 →
      let h := bandHeight p a y
      ∃ (E Z : E3 → Fin 2 → E3), ∀ {W₀ : E3 → ℝ},
      (∀ z ∈ countDomain S M δ i, 0 < W₀ z) → bandRegular E3 S (countDomain S M δ i) W₀ →
      ∀ {κ : ℝ → ℝ}, Continuous κ → Integrable κ → ∀ θ : ℝ, ∀ {t : ℝ}, 0 < t →
      let w := bandLabelAverage s W₀ p m a κ θ t y
      let f := bandHeightDensity F S h (w ∘ p) E Z
      let V := bandHeightField S h w
      ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧
        (∀ z ∈ S ∩ O, p z = z ∧ Orthonormal ℝ (E z) ∧
          ∀ k, ⟪gapBaseNormal S z z,E z k⟫ = 0) ∧
        (∀ᵐ z ∂(surfaceMeasure E3).restrict (S ∩ O),
          let A := fun k => gapTangentialShape S (gapBaseNormal S z) z (E z k)
          |bandHeightResidual F z (gapBaseNormal S z z) (E z) A h (Z z)| ≤
            ε / relativeCurvatureRadius S z ^ 2) ∧
        IntegrableOn f (S ∩ O) μ ∧ higherLocalTest S O 1 f 0 (bandHeightFlux F S V) 0 := by
  intro F δ hd N ε hε
  have hq : (1:ℝ) < 2 := by norm_num
  filter_upwards [band_height_product_hit hN hW he hG htarget hk hsub hfin hball
    hs hp hstat hstable hq hd N hε] with M hm
  intro i hi c hc p m s a hf y hy hne h
  obtain ⟨hd',e,j,u,H,W,hn,hj,hu,h0,_,_,_,_,hres,htest⟩ := hm i hi c hc p m s a hf y hy hne
  let d := cappedRadius S (‖c‖ / 100) c / 16384
  let Y := fun z => c + d • (j z + u z • e)
  let Q := j.toContinuousLinearMap.adjoint
  let R := fun z => d⁻¹ • Q (z-c)
  let T := nhGraphFrame j e u
  let g := nhChartGradient Q T H
  let B₂ := fun x => d⁻¹ • nhHessianColumn Q T x (fun k => ⟪g x,T k x⟫)
    (nhSlopePartial Q T H W x)
  let E := fun z k => T k (R z)
  let Z := fun z => B₂ (R z)
  have hperp (v) : ⟪e,j v⟫ = 0 := (hj _).mpr ⟨v,rfl⟩
  obtain ⟨_,hqn,hqj⟩ := nh_graph_projection hperp
  have hR (x) : R (Y x) = x := by
    unfold Y R Q
    rw [add_sub_cancel_left,map_smul,inv_smul_smul₀ hd'.ne',map_add,hqj,map_smul,hqn,
      smul_zero,add_zero]
  have hQ (x) (_ : x ∈ ball (0:Plane) 1) : (d⁻¹ • Q) (Y x - c) = x := hR _
  have hC (x) (hx : x ∈ ball (0:Plane) 1) : ContDiffAt ℝ 2 Y x :=
    contDiffAt_const.add ((contDiffAt_const (c := d)).smul
      (nh_graph_diff hn hperp (hu.1 x hx)).1)
  have hS (x) (hx : x ∈ ball (0:Plane) 1) : Y x ∈ S := (hu.2.2 x hx).1
  refine ⟨E,Z,?_⟩
  intro W₀ hw hreg κ hκ hint θ t ht w f V
  obtain ⟨r,⟨hr,hres'⟩,hr',hret,hint',hweak⟩ :=
    ((eventually_mem_nhdsWithin.and hres).and (htest hw hreg hκ hint θ ht)).exists
  have hr₀ : 0 < r := hr
  have hr₁ : r < 1 := hr'.trans (by norm_num)
  have hsub' : ball (0:Plane) r ⊆ ball 0 1 := ball_subset_ball hr₁.le
  have hopen : Y '' ball 0 r ∈ 𝓝[S] c := by
    have hY₀ : Y 0 = c := by simp [Y,h0]
    have hcov : Y '' ball 0 1 ∈ 𝓝[S] c := by
      rw [← hY₀]
      exact (hu.2.2 0 (mem_ball_self zero_lt_one)).2
    have ht₀ : Tendsto R (𝓝 c) (𝓝 (0:Plane)) := by
      have hR₀ : R c = 0 := by simp [R]
      rw [← hR₀]
      exact (show Continuous R from by unfold R; fun_prop).continuousAt.tendsto
    filter_upwards [hcov,mem_nhdsWithin_of_mem_nhds (ht₀ (ball_mem_nhds _ hr₀))] with z hz hz'
    obtain ⟨x,_,rfl⟩ := hz
    exact ⟨x,by simpa only [mem_preimage,hR] using hz',rfl⟩
  obtain ⟨O,ho,hco,hO⟩ := mem_nhdsWithin.mp hopen
  have hO' : S ∩ O ⊆ Y '' ball 0 r := fun _ hz => hO ⟨hz.2,hz.1⟩
  refine ⟨O,ho,hco,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := hO' hz
    have heq : E (Y x) = fun k => T k x := by simp only [E,hR]
    rw [heq]
    obtain ⟨horth,htan⟩ := nh_graph_frame_tangent hn hperp u x
    refine ⟨hret x (ball_subset_closedBall hx),horth,?_⟩
    change ∀ k, ⟪gapBaseNormal S (Y x) (Y x),T k x⟫ = 0
    rcases nh_sheet_shape hs hd' hn hj hu (hsub' hx) with ⟨h₁,_⟩|⟨h₁,_⟩
    · intro k
      rw [show gapBaseNormal S (Y x) (Y x) = nhGraphNormal j e u x from h₁]
      exact htan k
    · exact fun k => by rw [show gapBaseNormal S (Y x) (Y x) = -nhGraphNormal j e u x from h₁,
                          inner_neg_left,show ⟪nhGraphNormal j e u x,T k x⟫ = 0 from htan k,neg_zero]
  · apply ae_restrict_of_ae_restrict_of_subset hO'
    apply (higher_ae_image_iff (fun x hx => hC x (hsub' hx)) (fun x hx => hQ x (hsub' hx)) _).mpr
    filter_upwards [hres'] with x hx
    simp only [E,Z,hR]
    exact hx.2
  have h₀ : IsFiniteMeasure (volume.restrict (ball (0:Plane) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have heq (x) : f (Y x) =
      let A := fun k => gapTangentialShape S (gapBaseNormal S (Y x)) (Y x) (T k x)
      bandProductTrace F (Y x) (gapBaseNormal S (Y x) (Y x)) (fun k => T k x) A
        h (w ∘ p) (B₂ x) / ‖Y x‖^2 := by
    simp only [f,bandHeightDensity,E,Z,hR]
  apply band_height_surface_test hs hr₁ hC hS hQ hO'
  · simp only [heq]
    exact hint'.integrable (ENNReal.one_le_ofReal.mpr hq.le)
  intro ψ hψ hsup hu'
  simp only [heq]
  exact hweak ψ hψ hsup hu'

end RemovableSingularityLean.Weights
