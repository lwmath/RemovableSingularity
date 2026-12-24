/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHBandResidual
public import RemovableSingularityLean.Weights.BandProductTrace
public import RemovableSingularityLean.Weights.BandHeightWeighted
import RemovableSingularityLean.OneSidedCurvature.NHSheetOrientation
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The pointwise product trace on a physical tube chart

§6. The director and the shape can both change
sign. The flux and its divergence are unaffected.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace ContinuousLinearMap NormedSpace
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
  {Q : E3 →L[ℝ] Plane} {x : Plane}

variable {T : Set E3} {c n : E3} {i : Plane →ₗᵢ[ℝ] E3}
  {s : ℝ} {u H : Plane → ℝ} {h w : E3 → ℝ}

private theorem band_height_tangent_eval {ν v y : E3}
    (ht : ⟪ν,v⟫ = 0) (h : E3 → ℝ) : ⟪bandTangent ν h y,v⟫ = D h y v := by
  have he : svProj ν v = v := by
    change v - ⟪ν,v⟫ • ν = v
    rw [ht,zero_smul,sub_zero]
  unfold bandTangent
  rw [tube_proj_inner,he]
  change ⟪gradient h y,v⟫ = _
  rw [inner_gradient_left]

private theorem band_height_quotient {ν : E3} {a : Plane → ℝ} {v : Plane}
    (hX : DifferentiableAt ℝ X x)
    (ht : ⟪ν,D X x v⟫ = 0)
    (hh : DifferentiableAt ℝ h (X x)) (hw : DifferentiableAt ℝ w (X x))
    (hp : h (X x) ≠ 0) (ha : ∀ᶠ z in 𝓝 x, a z = w (X z) / h (X z)) :
    DifferentiableAt ℝ a x ∧ D a x v =
      ⟪bandTangent ν w (X x),D X x v⟫ / h (X x) -
      w (X x) * ⟪bandTangent ν h (X x),D X x v⟫ / h (X x)^2 := by
  have h₁ := hh.comp x hX
  have h₂ := hw.comp x hX
  have hd : DifferentiableAt ℝ a x := (h₂.mul (h₁.inv hp)).congr_of_eventuallyEq
    (ha.mono fun _ hx => hx.trans (div_eq_mul_inv _ _))
  have he : (fun z => a z * (h ∘ X) z) =ᶠ[𝓝 x] w ∘ X := by
    filter_upwards [ha,h₁.continuousAt.eventually_ne hp] with z hz hz'
    exact (congrArg (· * (h ∘ X) z) hz).trans (div_mul_cancel₀ _ hz')
  have hf := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_mul hd h₁, fderiv_comp _ hh hX, fderiv_comp _ hw hX] at hf
  have hv := DFunLike.congr_fun hf v
  simp only [add_apply,smul_apply,comp_apply,smul_eq_mul,Function.comp_apply,ha.self_of_nhds] at hv
  refine ⟨hd,?_⟩
  rw [band_height_tangent_eval ht,band_height_tangent_eval ht]
  field_simp at hv ⊢
  linarith

theorem band_height_product_point (hT : embedded_surface T) (hs : 0 < s) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) (hu : tubeWallUnit T c n s i u)
    (hx : x ∈ ball 0 1) (hh : ∀ y w (t : ℝ), F y (t • w) = |t| * F y w)
    (hH : ContDiffAt ℝ 1 H x) (hp : 0 < H x) (B : Fin 2 → E3) :
    let Y := fun z => c + s • (i z + u z • n)
    let N := nhGraphNormal i n u
    let E := nhGraphFrame i n u
    let Q := i.toContinuousLinearMap.adjoint
    let f := fun j => E j x
    let ν := gapBaseNormal T (Y x) (Y x)
    let A := fun j => gapTangentialShape T (gapBaseNormal T (Y x)) (Y x) (f j)
    let a := fun z => w (Y z) / (s * H z)
    let g := nhChartGradient Q E H x
    ContDiffAt ℝ 3 (Function.uncurry F) (Y x,N x) →
    DifferentiableAt ℝ h (Y x) → (∀ᶠ z in 𝓝 x, h (Y z) = s * H z) →
    DifferentiableAt ℝ w (Y x) →
    DifferentiableAt ℝ a x ∧ joP F (Y x,ν) = joP F (Y x,N x) ∧
    (w (Y x) / h (Y x)) • bandTangent ν h (Y x) = a x • g ∧
    bandProductTrace F (Y x) ν f A h w B =
      -(‖Y x‖^2) * joDiv F (Y x,N x) f (s⁻¹ • (fun j => D N x (Q (f j)))) (a x • g)
        (fun j => a x • B j + D a x ((s⁻¹ • Q) (f j)) • g) := by
  intro Y N E Q f ν A a g hg hd he hw
  have hperp (v) : ⟪n,i v⟫ = 0 := (hi _).mpr ⟨v,rfl⟩
  obtain ⟨_,ht,hpr,hj⟩ := nh_sheet_reference hT hs hn hi hu hx hh hg
  have hv : bandTangent ν h (Y x) = g := by
    unfold bandTangent
    rw [show svProj ν = svProj (N x) from hpr]
    exact nh_sheet_tangent hs hn hperp (hu.1 x hx) hH hd he
  let X := fun z => i z + u z • n
  have hdX : DifferentiableAt ℝ X x :=
    (nh_graph_diff hn hperp (hu.1 x hx)).1.differentiableAt (by decide)
  have hdY : HasFDerivAt Y (s • D X x) x := (hdX.hasFDerivAt.const_smul s).const_add c
  have hq (j) : D Y x ((s⁻¹ • Q) (f j)) = f j := by
    have hq' : D X x (Q (f j)) = f j :=
      nh_graph_tangent_inverse hn hperp (hu.1 x hx) ((nh_graph_frame_tangent hn hperp u x).2 j)
    rw [hdY.fderiv,smul_apply,smul_apply,map_smul,hq',smul_inv_smul₀ hs.ne']
  have ht' (j) : ⟪ν,D Y x ((s⁻¹ • Q) (f j))⟫ = 0 := by rw [hq]; exact ht j
  have heq : ∀ᶠ z in 𝓝 x, a z = w (Y z) / h (Y z) :=
    he.mono fun z hz => by rw [hz]
  have hpos : h (Y x) ≠ 0 := he.self_of_nhds.trans_ne (mul_pos hs hp).ne'
  have ha (j) := band_height_quotient hdY.differentiableAt (ht' j) hd hw hpos heq
  have hder (j) := (ha j).2
  simp only [hq,hv] at hder
  refine ⟨(ha 0).1,?_,by rw [hv,← heq.self_of_nhds],?_⟩
  · rcases nh_sheet_shape hT hs hn hi hu hx with ⟨hν,_⟩|⟨hν,_⟩
    · rw [show ν = N x from hν]
    · rw [show ν = -N x from hν]; exact tube_hessian_even (hh _) _
  have hdiv (v : E3) (C : Fin 2 → E3) : joDiv F (Y x,ν) f A v C =
      joDiv F (Y x,N x) f (s⁻¹ • (fun j => D N x (Q (f j)))) v C := by
    simpa only [joJacobi,mul_zero,add_zero] using hj 0 v C
  simp only [bandProductTrace,hdiv,hv,hder,← heq.self_of_nhds]

end RemovableSingularityLean.Weights

/-!
## The scaled graph is an admissible test chart

§6. Restrict the given weak derivatives to an interior
disk and use the inverse physical scale in the horizontal projection.
-/

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
  {Q : E3 →L[ℝ] Plane} {x : Plane}

variable {r : ℝ} {q : ℝ≥0∞}
local notation "K" => closedBall (0:Plane) r
local notation "U" => ball (0:Plane) r
local notation "μ" => volume.restrict (ball (0:Plane) r)
variable {T : Set E3} {c n : E3} {i : Plane →ₗᵢ[ℝ] E3}
  {s : ℝ} {u H : Plane → ℝ} {h w : E3 → ℝ}

theorem band_height_graph_flux (hs : 0 < s) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) (hu : tubeWallUnit T c n s i u)
    (hh : ∀ y w (t : ℝ), F y (t • w) = |t| * F y w)
    {W : Fin 2 → Fin 2 → Plane → ℝ} (hr : r < 1/2) (hp : 1 ≤ q)
    (hH : ∀ x ∈ ball (0:Plane) (1/2), ContDiffAt ℝ 1 H x)
    (hw : ∀ k j,
      let D₀ := ball (0:Plane) (1/2)
      MemLp (W k j) q (volume.restrict D₀) ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D₀ →
        (∫ x in D₀, ψ x * W k j x) = -(∫ x in D₀, D ψ x (b j) * D H x (b k)))
    {a : Plane → ℝ} :
    let Y := fun z => c + s • (i z + u z • n)
    let N := nhGraphNormal i n u
    let E := nhGraphFrame i n u
    let Q := i.toContinuousLinearMap.adjoint
    let g := nhChartGradient Q E H
    let B := fun x => s⁻¹ • nhHessianColumn Q E x (fun j => ⟪g x,E j x⟫)
      (nhSlopePartial Q E H W x)
    let A := fun x => s⁻¹ • (fun j => D N x (Q (E j x)))
    let R := fun x => joDiv F (Y x,N x) (fun j => E j x) (A x) (a x • g x)
      (fun j => a x • B x j + D a x ((s⁻¹ • Q) (E j x)) • g x)
    (∀ x ∈ K, ContDiffAt ℝ 3 (Function.uncurry F) (Y x,N x)) →
    (∃ C, LipschitzOnWith C a K) → (∀ᵐ x ∂μ, DifferentiableAt ℝ a x) →
    MemLp (fun x => joArea Y x * R x) q μ ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      IntegrableOn (fun x => joArea Y x * joP F (Y x,N x) (svGrad Y ψ x) (a x • g x)) U ∧
      (∫ x in U, ψ x * (joArea Y x * R x)) =
        -(∫ x in U, joArea Y x * joP F (Y x,N x) (svGrad Y ψ x) (a x • g x)) := by
  intro Y N E Q g B A R hg ha hd
  let X := fun z => i z + u z • n
  have hsub : K ⊆ ball (0:Plane) 1 := closedBall_subset_ball (hr.trans (by norm_num))
  have hperp (v) : ⟪n,i v⟫ = 0 := (hi _).mpr ⟨v,rfl⟩
  have hx (x) (hx : x ∈ ball (0:Plane) 1) := nh_graph_diff hn hperp (hu.1 x hx)
  have hc (x) (h : x ∈ K) : ContDiffAt ℝ 2 Y x :=
    contDiffAt_const.add ((contDiffAt_const (c := s)).smul (hx x (hsub h)).1)
  have hN (x) (h : x ∈ K) : ContDiffAt ℝ 1 N x := (hx x (hsub h)).2.1
  have hY (x) (h : x ∈ ball (0:Plane) 1) : D Y x = s • D X x :=
    ((((hx x h).1.differentiableAt (by decide)).hasFDerivAt.const_smul s).const_add c).fderiv
  have hq (x) (h : x ∈ ball (0:Plane) 1) (v) : (s⁻¹ • Q) (D Y x v) = v := by
    have hl : Q (D X x v) = v := (hx x h).2.2.2 v
    rw [hY x h,smul_apply,smul_apply,map_smul,hl,inv_smul_smul₀ hs.ne']
  have hi' (x) (h : x ∈ K) : ∀ᶠ y in 𝓝 x, Function.Injective (D Y y) :=
    (isOpen_ball.eventually_mem (hsub h)).mono fun y hy =>
      Function.LeftInverse.injective (g := ⇑(s⁻¹ • Q)) (hq y hy)
  have ht (x) (h : x ∈ K) : ∀ᶠ y in 𝓝 x, ∀ j, ⟪N y,D Y y (b j)⟫ = 0 := by
    filter_upwards [isOpen_ball.eventually_mem (hsub h)] with y hy j
    have hz : ⟪N y,D X y (b j)⟫ = 0 := (hx y hy).2.2.1 _
    rw [hY y hy,smul_apply,real_inner_smul_right,hz,mul_zero]
  have hE (j) (x) (h : x ∈ K) : ContDiffAt ℝ 1 (E j) x :=
    nh_graph_frame_smooth hn hperp (hN x h) j
  have he (x) := nh_graph_frame_tangent hn hperp u x
  exact band_height_weighted_disk (Q := Q) (s := s) hc hi' hN
    (fun x _ => (nh_graph_unit hn hperp u x).1) ht hg (fun x _ => hh (Y x))
    (fun x h => hq x (hsub h)) hE (fun _ _ => Eventually.of_forall fun y => (he y).1)
    (fun _ _ => Eventually.of_forall fun y => (he y).2) hp
    (band_height_subdisk hr hH hw) ha hd

end RemovableSingularityLean.Weights

/-!
## Distributional meaning of the product trace of one height

§6 gives the factor −|y|². The product trace integrated
against the cylindrical area therefore has positive flux pairing.
-/

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
  {Q : E3 →L[ℝ] Plane} {x : Plane}

variable {r : ℝ} {q : ℝ≥0∞}
local notation "K" => closedBall (0:Plane) r
local notation "U" => ball (0:Plane) r
local notation "μ" => volume.restrict (ball (0:Plane) r)
variable {T : Set E3} {c n : E3} {i : Plane →ₗᵢ[ℝ] E3}
  {s : ℝ} {u H : Plane → ℝ} {h w : E3 → ℝ}

theorem band_height_product_disk (hT : embedded_surface T) (hs : 0 < s) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) (hu : tubeWallUnit T c n s i u)
    (hh : ∀ y w (t : ℝ), F y (t • w) = |t| * F y w)
    {W : Fin 2 → Fin 2 → Plane → ℝ} (hr : r < 1/2) (hp : 1 ≤ q)
    (hH : ∀ x ∈ ball (0:Plane) (1/2), ContDiffAt ℝ 1 H x)
    (hw : ∀ k j,
      let D₀ := ball (0:Plane) (1/2)
      MemLp (W k j) q (volume.restrict D₀) ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D₀ →
        (∫ x in D₀, ψ x * W k j x) = -(∫ x in D₀, D ψ x (b j) * D H x (b k))) :
    let Y := fun z => c + s • (i z + u z • n)
    let N := nhGraphNormal i n u
    let E := nhGraphFrame i n u
    let Q := i.toContinuousLinearMap.adjoint
    let g := nhChartGradient Q E H
    let B := fun x => s⁻¹ • nhHessianColumn Q E x (fun j => ⟪g x,E j x⟫)
      (nhSlopePartial Q E H W x)
    let ν := fun x => gapBaseNormal T (Y x) (Y x)
    let f := fun x j => E j x
    let A := fun x j => gapTangentialShape T (gapBaseNormal T (Y x)) (Y x) (f x j)
    let L := fun x => bandProductTrace F (Y x) (ν x) (f x) (A x) h w (B x)
    let V := fun x => (w (Y x) / h (Y x)) • bandTangent (ν x) h (Y x)
    (∀ x ∈ K, ContDiffAt ℝ 3 (Function.uncurry F) (Y x,N x)) →
    (∀ x ∈ K, 0 < H x) → (∀ x ∈ K, 0 < ‖Y x‖) →
    (∃ C, LipschitzOnWith C (w ∘ Y) K) →
    (∀ᵐ x ∂μ, DifferentiableAt ℝ h (Y x) ∧ (∀ᶠ z in 𝓝 x, h (Y z) = s * H z) ∧
      DifferentiableAt ℝ w (Y x)) →
    MemLp (fun x => joArea Y x * (L x / ‖Y x‖^2)) q μ ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      IntegrableOn (fun x => joArea Y x * joP F (Y x,ν x) (svGrad Y ψ x) (V x)) U ∧
      (∫ x in U, ψ x * (joArea Y x * (L x / ‖Y x‖^2))) =
        ∫ x in U, joArea Y x * joP F (Y x,ν x) (svGrad Y ψ x) (V x) := by
  intro Y N E Q g B ν f A L V hg hpos hrad hLip hd
  let a := fun x => w (Y x) / (s * H x)
  let A₀ := fun x => s⁻¹ • (fun j => D N x (Q (E j x)))
  let R := fun x => joDiv F (Y x,N x) (f x) (A₀ x) (a x • g x)
    (fun j => a x • B x j + D a x ((s⁻¹ • Q) (E j x)) • g x)
  have hsub : K ⊆ ball (0:Plane) (1/2) := closedBall_subset_ball hr
  have ha : ∃ C, LipschitzOnWith C a K := by
    obtain ⟨C,hC⟩ := hLip
    have hi' (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (fun z => (s * H z)⁻¹) x :=
      (contDiffAt_const.mul (hH x (hsub hx))).inv (mul_pos hs (hpos x hx)).ne'
    simpa only [a,div_eq_mul_inv,Function.comp_apply] using band_height_lip_product hC hi'
  have he : ∀ᵐ x ∂μ, DifferentiableAt ℝ a x ∧ joP F (Y x,ν x) = joP F (Y x,N x) ∧
      V x = a x • g x ∧ L x / ‖Y x‖^2 = -R x := by
    filter_upwards [hd,ae_restrict_mem measurableSet_ball] with x hx hxu
    have hk : x ∈ K := ball_subset_closedBall hxu
    have hx' : x ∈ ball (0:Plane) 1 := ball_subset_ball (by norm_num) (hsub hk)
    obtain ⟨hd',hP,hV,hL⟩ := band_height_product_point hT hs hn hi hu hx' hh
      (hH x (hsub hk)) (hpos x hk) (B x) (hg x hk) hx.1 hx.2.1 hx.2.2
    refine ⟨hd',hP,hV,?_⟩
    have hr' := (hrad x hk).ne'
    rw [show L x = -(‖Y x‖^2) * R x from hL]
    field_simp
  obtain ⟨hm,hj⟩ := band_height_graph_flux (a := a) hs hn hi hu hh hr hp hH hw
    hg ha (he.mono fun _ hx => hx.1)
  have hL : (fun x => joArea Y x * (L x / ‖Y x‖^2)) =ᵐ[μ]
      fun x => -(joArea Y x * R x) := by
    filter_upwards [he] with x hx
    rw [hx.2.2.2,mul_neg]
  refine ⟨MemLp.ae_eq hL.symm hm.neg,?_⟩
  intro ψ hψ hsup ht
  obtain ⟨hi',heq⟩ := hj ψ hψ hsup ht
  have hV : (fun x => joArea Y x * joP F (Y x,ν x) (svGrad Y ψ x) (V x)) =ᵐ[μ]
      fun x => joArea Y x * joP F (Y x,N x) (svGrad Y ψ x) (a x • g x) := by
    filter_upwards [he] with x hx
    rw [hx.2.1,hx.2.2.1]
  refine ⟨Integrable.congr hi' hV.symm,?_⟩
  rw [integral_congr_ae hV]
  have hl' : (fun x => ψ x * (joArea Y x * (L x / ‖Y x‖^2))) =ᵐ[μ]
      fun x => -(ψ x * (joArea Y x * R x)) := by
    filter_upwards [hL] with x hx
    exact (congrArg (ψ x * ·) hx).trans (mul_neg _ _)
  rw [integral_congr_ae hl', integral_neg]
  exact neg_eq_iff_eq_neg.mpr heq

end RemovableSingularityLean.Weights
