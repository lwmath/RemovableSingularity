/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOImmersion
public import RemovableSingularityLean.LocalGeometry.SVWeightedProduct
public import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
public import RemovableSingularityLean.LocalGeometry.LogGapChart
public import RemovableSingularityLean.LocalGeometry.LogGapEquation
import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import RemovableSingularityLean.LocalGeometry.ChartScale
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import RemovableSingularityLean.LocalGeometry.SVArea
import RemovableSingularityLean.LocalGeometry.SVWeightedIntegral
import RemovableSingularityLean.OneSidedCurvature.NHJacobiCoefficients

/-!
# Stationary shape at an arbitrary interior point

§2. Restrict to a ball in the stationary window, pull it
back by a dilation and apply the immersed equation at its center.
The original coordinates may place the base point at the origin.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1

variable {F : E3 → E3 → ℝ} {S O U : Set E3} {X N : E → E3} {x : E3} {r l : ℝ} {p : E}

private theorem nh_local_dilation
    (hs : embedded_surface S) (hstat : stationary F S O)
    (hx : O ∈ 𝓝 x) (hu : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧
      let Y := fun y : E3 => x + r • y
      MapsTo Y Ω U ∧ embedded_surface (Y ⁻¹' S) ∧
      stationary (fun y z => F (Y y) z) (Y ⁻¹' S) (Ω \ {0}) := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hx hu)
  let Y := fun y : E3 => x + r • y
  have ha (y) (hy : y ∈ Ω) : Y y ∈ O ∩ U := by
    apply hsub
    rw [mem_ball,dist_eq_norm,show Y y = x + r • y by rfl,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hr).trans_eq (mul_one r)
  refine ⟨r,hr,fun _ hy => (ha _ hy).2,embedded_surface_dilation hr hs,
    stationary_chart_dilation hr ?_⟩
  have hsur : Function.Surjective Y := fun z =>
    ⟨r⁻¹ • (z-x),by simp [Y,smul_inv_smul₀ hr.ne']⟩
  change stationary F (Y '' (Y ⁻¹' S)) (Y '' (Ω \ {0}))
  rw [hsur.image_preimage]
  intro V hV W ho hk hw
  refine hstat V hV W ho hk (hw.trans ?_)
  rintro _ ⟨y,hy,rfl⟩
  exact (ha y hy.1).1

private theorem nh_curvature_dilate (F : E3 → E3 → ℝ) (x n : E3) (hr : 0 < r)
    (f : Fin 2 → E3) (T : E3 →L[ℝ] E3) :
    joCurvature (fun y z => F (x+r • y) z) (0,n) f (fun j => T (f j)) =
      r * joCurvature F (x,n) f (fun j => (r⁻¹ • T) (f j)) := by
  have ht : mixedNormalTrace (fun y => F (x + r • y)) 0 n = r * mixedNormalTrace F x n := by
    rw [mixedNormalTrace_dilate (G := fun y => F (x + y)),smul_zero]
    simp only [mixedNormalTrace,fderiv_comp_add_left (f := fun z => gradient (F z) n),add_zero]
  unfold joCurvature joH joP
  dsimp only
  rw [ht,mul_add,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_zero,add_zero,smul_apply,map_smul,smul_eq_mul,
    mul_inv_cancel_left₀ hr.ne']

/-- Both the immersion and the integrand need only be regular in
a neighborhood of the point. No point is removed from the patch. -/
theorem nh_local_shape (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hs : embedded_surface S) (hstat : stationary F S O)
    (ho : O ∈ 𝓝 (X p)) (hu : U ∈ 𝓝 (X p)) (hx : ∀ᶠ y in 𝓝 p, X y ∈ S)
    (hc : ContDiffAt ℝ 2 X p) (hi : Function.Injective (D X p))
    (hN : DifferentiableAt ℝ N p) (hn : ∀ᶠ y in 𝓝 p, ‖N y‖ = 1)
    (ht : ∀ᶠ y in 𝓝 p, ∀ v, ⟪N y,D X y v⟫ = 0) :
    ∃ A : E3 →L[ℝ] E3, (∀ j, A (D X p (b j)) = D N p (b j)) ∧
      (∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫) ∧ A (N p) = 0 ∧
      ∀ f : Fin 2 → E3, Orthonormal ℝ f → (∀ j, ⟪N p,f j⟫ = 0) →
        joCurvature F (X p,N p) f (fun j => A (f j)) = 0 := by
  obtain ⟨r,hr,hsub,hs',hstat'⟩ := nh_local_dilation hs hstat ho hu
  let Y := fun y : E3 => X p + r • y
  let G := fun y z => F (Y y) z
  let J := fun y => r⁻¹ • (X y - X p)
  have hc' : ContDiffAt ℝ 2 J p := (hc.sub contDiffAt_const).const_smul _
  have hd (y) : D J y = r⁻¹ • D X y := by
    change D (r⁻¹ • fun v => X v - X p) y = _
    rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_sub_const]
  have hi' : Function.Injective (D J p) := by
    rw [hd]
    intro v w h
    exact hi (smul_right_injective _ (inv_ne_zero hr.ne') h)
  have ht' : ∀ᶠ y in 𝓝 p, ∀ v, ⟪N y,D J y v⟫ = 0 := by
    filter_upwards [ht] with y hy v
    rw [hd,smul_apply,real_inner_smul_right,hy,mul_zero]
  have hx' : ∀ᶠ y in 𝓝 p, J y ∈ Y ⁻¹' S := by
    filter_upwards [hx] with y hy
    simpa only [mem_preimage,Y,J,smul_inv_smul₀ hr.ne',add_sub_cancel] using hy
  have hg' (y) (hy : y ∈ Ω) (z) (hz : z ≠ 0) : ContDiffAt ℝ 3 (Function.uncurry G) (y,z) :=
    contDiffAt_chartScale (F := Function.uncurry F) (x₀ := X p) (t := r) (p := (y,z))
      (hg _ (hsub hy) z hz)
  have hp : J p = 0 := by simp [J]
  obtain ⟨T,hdT,ha,hz,hcurv⟩ := jo_patch_shape (F := G) hl (fun _ hy => hb _ (hsub hy))
    (fun _ hy => hh _ (hsub hy)) hg' hs' hstat'
    (show J p ∈ Ω by rw [hp]; exact mem_ball_self one_pos) hx' hc' hi' hN hn ht'
  refine ⟨r⁻¹ • T,?_,?_,?_,?_⟩
  · intro j
    rw [← hdT,hd,smul_apply,smul_apply,map_smul]
  · intro v w
    rw [smul_apply,smul_apply,real_inner_smul_left,
      real_inner_smul_right,ha]
  · rw [smul_apply,hz,smul_zero]
  · intro f hf htf
    have hu' := hcurv f hf htf
    rw [hp] at hu'
    apply (mul_eq_zero.mp ((nh_curvature_dilate F (X p) (N p) hr f T).symm.trans hu')).resolve_left hr.ne'

end RemovableSingularityLean.OneSidedCurvature

/-!
## Weak cancellation for a relatively compact test

§2. Extend the product of height and test by zero. The
extension is C¹ at the edge because its support is compact in the
open disk. The weak Newton identity applies at this regularity.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {F : E3 → E3 → ℝ} {X N : E → E3} {r : ℝ} {w h ψ R : E → ℝ}
local notation "Z" => (fun y => (X y,N y))
local notation "U" => ball (0 : E) r
local notation "K" => closedBall (0 : E) r

private theorem nh_flux_weight (hh : ContDiffOn ℝ 1 h U)
    (hψ : ContDiffOn ℝ 1 ψ U) (hk : HasCompactSupport ((U).domRestrict ψ)) :
    ∃ w : E → ℝ, (∀ x ∈ K, ContDiffAt ℝ 1 w x) ∧ HasCompactSupport w ∧
      tsupport w ⊆ U ∧ ∀ x ∈ U, w =ᶠ[𝓝 x] h*ψ := by
  let k := Subtype.val '' tsupport ((U).domRestrict ψ)
  have hc : IsCompact k := hk.isCompact.image continuous_subtype_val
  have hs : k ⊆ U := fun _ ⟨z,_,he⟩ => he ▸ z.property
  let u := (U).indicator (h*ψ)
  have he (x) (hx : x ∈ U) : u =ᶠ[𝓝 x] h*ψ :=
    (isOpen_ball.eventually_mem hx).mono fun _ hy => indicator_of_mem hy _
  have ht : tsupport u ⊆ k := by
    refine closure_minimal ?_ hc.isClosed
    intro x hx
    by_cases h₁ : x ∈ U
    · refine ⟨⟨x,h₁⟩,subset_tsupport _ ?_,rfl⟩
      change ψ x ≠ 0
      intro hz
      exact hx (by simp [u,h₁,hz])
    · exact (hx (indicator_of_notMem h₁ _)).elim
  refine ⟨u,?_,hc.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hs,he⟩
  intro x _
  by_cases hx : x ∈ U
  · exact ((hh.mul hψ).contDiffAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq (he x hx)
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  have hx' : x ∈ kᶜ := fun h' => hx (hs h')
  filter_upwards [hc.isClosed.isOpen_compl.eventually_mem hx'] with y hy
  exact image_eq_zero_of_notMem_tsupport (fun h' => hy (ht h'))

private theorem nh_zero_area (hX : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : IntegrableOn (fun x => joArea X x * R x) U)
    (hz : (∫ x in U, joArea X x * R x) = 0) :
    IntegrableOn R U (gapParamArea X) ∧ (∫ x in U, R x ∂gapParamArea X) = 0 := by
  let _ := sv_plane_haar
  have hc : ∀ x ∈ U, ContDiffAt ℝ 1 X x := fun x hx =>
    (hX x (ball_subset_closedBall hx)).of_le (by decide)
  have he := Measure.isAddLeftInvariant_eq_smul (surfaceMeasure E) volume
  constructor
  · apply (integrableOn_gapParamArea_iff measurableSet_ball hc _).mpr
    rw [IntegrableOn,he,Measure.restrict_smul]
    exact hi.smul_measure_nnreal
  · rw [integral_gapParamArea measurableSet_ball hc,he,Measure.restrict_smul,
      integral_smul_nnreal_measure]
    change svAreaFactor * (∫ x in U, joArea X x * R x) = 0
    rw [hz,mul_zero]

/-- Integrate a difference identified pointwise as the two fluxes
of the polarized variation. The measure uses the actual Jacobian. -/
theorem nh_flux_zero (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x)
    (ht : ∀ x ∈ K, ∀ j, ⟪N x,D X x (b j)⟫ = 0)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ContDiffOn ℝ 1 h U) (hψ : ContDiffOn ℝ 1 ψ U)
    (hk : HasCompactSupport ((U).domRestrict ψ))
    (he : ∀ x ∈ U,
      (∑ j, D (svWeight X (h*ψ) (svC F ∘ Z) j) x (b j)) +
        svNewton X N (h*ψ) (svB F ∘ Z) x = joArea X x * R x) :
    IntegrableOn R U (gapParamArea X) ∧ (∫ x in U, R x ∂gapParamArea X) = 0 := by
  obtain ⟨w,hw,hkw,htw,hew⟩ := nh_flux_weight hh hψ hk
  let G := svWeight X w (svC F ∘ Z)
  let V := svNewtonTest X w (svB F ∘ Z)
  have hz (x) (hx : x ∈ K) : ContDiffAt ℝ 1 Z x :=
    ((hc x hx).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).prodMk (hN x hx)
  apply (fun a : IntegrableOn (fun x => joArea X x * R x) U ∧
      (∫ x in U, joArea X x * R x) = 0 => nh_zero_area hc a.1 a.2)
  refine sv_weighted_divergence
    (R := fun x => joArea X x * R x) (V := V) (G := G) ?_ ?_ hN ?_
  · intro j i
    have hv : tsupport (V j i) ⊆ tsupport w := by
      refine closure_mono fun x hx h => hx ?_
      simp [V,svNewtonTest,svWeight,h]
    refine ⟨?_,hkw.of_isClosed_subset (isClosed_tsupport _) hv,hv.trans htw⟩
    exact fun x hx => sv_newton_smooth (hc x hx) (hi x hx) (ht x hx)
      (hw x hx) ((sv_fields (hg x hx)).1.comp x (hz x hx)) j i
  · intro j
    have hv : tsupport (G j) ⊆ tsupport w := by
      refine closure_mono fun x hx h => hx ?_
      simp [G,svWeight,h]
    refine ⟨?_,hkw.of_isClosed_subset (isClosed_tsupport _) hv,hv.trans htw⟩
    exact fun x hx => sv_weight_smooth (hc x hx) (hi x hx) (ht x hx)
      (hw x hx) ((sv_fields (hg x hx)).2.comp x (hz x hx)) j
  · intro x hx
    have hG (j) : G j =ᶠ[𝓝 x] svWeight X (h*ψ) (svC F ∘ Z) j := by
      filter_upwards [hew x hx] with y hy
      simp only [G,svWeight,hy]
    have hV (j i) : V j i =ᶠ[𝓝 x] svNewtonTest X (h*ψ) (svB F ∘ Z) j i := by
      filter_upwards [hew x hx] with y hy
      simp only [V,svNewtonTest,svWeight,hy]
    rw [Finset.sum_add_distrib,← he x hx]
    simp only [svNewton,fun j => (hG j).fderiv_eq (𝕜 := ℝ),
      fun j i => (hV j i).fderiv_eq (𝕜 := ℝ)]

end RemovableSingularityLean.OneSidedCurvature

/-!
## The Jacobi pairing on a stationary patch

§2. The shape and its stationary trace are obtained from
the immersed base. The integrated normal Hessian equals the Jacobi
form with the positive gradient sign.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {F : E3 → E3 → ℝ} {S Ω O : Set E3} {X N : E → E3} {r l : ℝ} {h ψ : E → ℝ}
  {i : E → E →ₗᵢ[ℝ] E3} {e : E → E ≃L[ℝ] E} {B : E → Shape}
local notation "Z" => (fun y => (X y,N y))
local notation "U" => ball (0 : E) r
local notation "K" => closedBall (0 : E) r

/-- Pair the height and test gradients with the vertical Hessian,
then subtract the potential using the actual shape columns. -/
@[expose] noncomputable def nhJacobiPair (F : E3 → E3 → ℝ) (X N : E → E3)
    (i : E → E →ₗᵢ[ℝ] E3) (B : E → Shape) (h ψ : E → ℝ) (x : E) : ℝ :=
  let f := fun j => i x (b j)
  let a := fun j => i x ((B x).toEuclideanLin (b j))
  joP F (X x,N x) (svGrad X h x) (svGrad X ψ x) - joQ F (X x,N x) f a * h x * ψ x

private theorem nh_shape_columns {x : E} {A : E3 →L[ℝ] E3}
    (ht : ∀ j, A (D X x (b j)) = D N x (b j))
    (hd : HasFDerivAt X ((i x).toContinuousLinearMap.comp (e x).toContinuousLinearMap) x)
    (hn : HasFDerivAt N ((i x).toContinuousLinearMap.comp
      ((B x).toEuclideanLin.toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x) :
    ∀ v, A (i x v) = i x ((B x).toEuclideanLin v) := by
  have he (w) : A (D X x w) = D N x w := by
    rw [← (b).sum_repr w]
    simp only [map_sum,map_smul,ht]
  intro v
  have hv := he ((e x).symm v)
  rw [hd.fderiv,hn.fderiv] at hv
  change A (i x (e x ((e x).symm v))) = i x ((B x).toEuclideanLin (e x ((e x).symm v))) at hv
  rwa [ContinuousLinearEquiv.apply_symm_apply] at hv

private theorem nh_pair_integral {P Y : E → ℝ}
    (hz : IntegrableOn (P-Y) U (gapParamArea X) ∧ (∫ x in U, (P-Y) x ∂gapParamArea X) = 0)
    (hy : IntegrableOn Y U (gapParamArea X)) :
    IntegrableOn P U (gapParamArea X) ∧
      (∫ x in U, P x ∂gapParamArea X) = ∫ x in U, Y x ∂gapParamArea X := by
  have hp := hz.1.add hy
  rw [sub_add_cancel] at hp
  exact ⟨hp,sub_eq_zero.mp ((integral_sub' hp hy).symm.trans hz.2)⟩

/-- The base Hessian against a relatively compact test is the Jacobi
pairing. The choice of frame and area are those of the Euler equations. -/
theorem nh_jacobi_integral
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hs : embedded_surface S) (hstat : stationary F S O)
    (hopen : IsOpen Ω) (hO : ∀ x ∈ U, O ∈ 𝓝 (X x))
    (hX : MapsTo X U S) (hpos : MapsTo X K Ω)
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x) (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x) (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ v, ⟪N x,D X x v⟫ = 0)
    (he : ∀ x ∈ U, HasFDerivAt X ((i x).toContinuousLinearMap.comp (e x).toContinuousLinearMap) x)
    (hd : ∀ x ∈ U, HasFDerivAt N ((i x).toContinuousLinearMap.comp
      ((B x).toEuclideanLin.toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hp : ∀ x ∈ U, ∀ v, ⟪N x,i x v⟫ = 0)
    (hu : ContDiffOn ℝ 1 h U) (hv : ContDiffOn ℝ 1 ψ U)
    (hk : HasCompactSupport ((U).domRestrict ψ)) :
    let R := fun x => gapRaise (e x).symm
    let L := gapFrameDensity (Function.uncurry F) X N i B
    let Y := fun x => D (D (L x)) 0 (gapTestJet R h x) (gapTestJet R ψ x)
    let P := nhJacobiPair F X N i B h ψ
    IntegrableOn Y U (gapParamArea X) →
      IntegrableOn P U (gapParamArea X) ∧
      (∫ x in U, P x ∂gapParamArea X) = ∫ x in U, Y x ∂gapParamArea X := by
  intro R L Y P hY
  have ht' x hx j := ht x hx (b j)
  have hg' (x) (hx : x ∈ K) := hg _ (hpos hx) _ (norm_ne_zero_iff.mp
    ((hn x hx).trans_ne one_ne_zero))
  refine nh_pair_integral (P := P) (Y := Y) (nh_flux_zero hc hi hN ht' hg' hu hv hk ?_) hY
  intro x hx
  have h := ball_subset_closedBall hx
  have ho := isOpen_ball.eventually_mem hx
  have hsub := ho.mono fun _ hy => ball_subset_closedBall hy
  obtain ⟨A,hT,ha,hz,hcurv⟩ := nh_local_shape hl hb hh hg hs hstat
    (hO x hx) (hopen.mem_nhds (hpos h))
    (ho.mono fun _ hy => hX hy) (hc x h) (hi x h) ((hN x h).differentiableAt one_ne_zero)
    (hsub.mono hn) (hsub.mono ht)
  let f := fun j => i x (b j)
  have hf : Orthonormal ℝ f := (b).orthonormal.comp_linearIsometry _
  have htf j := hp x hx (b j)
  have hcol := nh_shape_columns hT (he x hx) (hd x hx)
  have hr := nh_jacobi_point (hc x h) (hsub.mono hi) (hN x h) (hn x h) (hsub.mono ht')
    (hg' x h) ((hopen.eventually_mem (hpos h)).mono hh) hT ha hz hf htf
    (hcurv f hf htf) (hp x hx) hcol (he x hx)
    (hu.contDiffAt (isOpen_ball.mem_nhds hx)) (hv.contDiffAt (isOpen_ball.mem_nhds hx))
  dsimp only [f] at hr
  simp only [hcol] at hr
  exact hr

end RemovableSingularityLean.OneSidedCurvature
