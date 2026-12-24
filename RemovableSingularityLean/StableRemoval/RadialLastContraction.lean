/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialLastNorms
public import RemovableSingularityLean.Weights.BandMomentZPoint
import RemovableSingularityLean.Weights.BandMomentZNorm
import RemovableSingularityLean.Weights.InitialGradient
import RemovableSingularityLean.Weights.InitialRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import RemovableSingularityLean.Weights.BandMomentZ
import RemovableSingularityLean.Weights.BandRareLater
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.LocalGeometry.ChartHorizontalReverse
import RemovableSingularityLean.LocalGeometry.ChartHessian
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The contraction in the corrected last measure

§7. Use the same test and tensor throughout the iteration.
The tested edge inequality controls each entering square separately
by positivity on the difference of the two vector fields. Choose the
tolerance for the operator and the exceptional set after fixing the
number of steps but before passing to large scales.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Real InnerProductSpace Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights OrderedLine
open scoped ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure

private theorem radial_last_tensor {F : E3 → E3 → ℝ} {x n : E3} {L : ℝ} (hL : 0 < L)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hb : mixed_derivatives_bounded (N := E3) F x n L⁻¹) :
    ‖joP F (x,n)‖ ≤ L⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu =>
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have h := (ordered_mixed_of_mixed_derivatives_bounded hg hb ![u,v,u]
    (by intro i; fin_cases i <;> first | exact hu | exact hv)).2.2.2.2.1
  rw [iteratedFDeriv_two_apply] at h
  change ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n) (0,u) (0,v)‖ ≤ L⁻¹ at h
  rw [← chart_vertical_hessian (hg.of_le (by decide))] at h
  exact h

private theorem radial_last_square_bound {V : Set E3} {w q : E3 → ℝ} {Γ A : E3 → E3}
    {P : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {r : ℝ}
    (hV : MeasurableSet V) (hr : 0 ≤ r) (hw : ∀ x ∈ V, 0 ≤ w x)
    (hp : ∀ x ∈ V, ∀ v, 0 ≤ P x v v)
    (hs : ∀ x ∈ V, P x (Γ x) (A x) = P x (A x) (Γ x))
    (hq : ∀ x ∈ V, P x (A x) (A x) ≤ q x) :
    let I := fun f : E3 → ℝ => ∫ x in V, f x ∂μ
    let B := fun x => w x * q x
    let H := fun x => w x * P x (A x) (Γ x)
    let G := fun x => w x * P x (Γ x) (Γ x)
    IntegrableOn B V μ → IntegrableOn H V μ → IntegrableOn G V μ →
    I B ≤ I H + r^2/2 → √(I B) ≤ √(I G) + r := by
  intro I B H G hiB hiH hiG ht
  have hG : 0 ≤ I G := setIntegral_nonneg hV fun x hx => mul_nonneg (hw x hx) (hp x hx _)
  have he : 2*I H ≤ I G + I B := by
    unfold I
    rw [← integral_const_mul,← integral_add hiG hiB]
    refine setIntegral_mono_on (hiH.const_mul _) (hiG.add hiB) hV ?_
    intro x hx
    have h := hp x hx (Γ x - A x)
    simp only [map_sub,sub_apply,hs x hx] at h
    change 2*H x ≤ G x + B x
    unfold H G B
    linarith only [mul_le_mul_of_nonneg_left (hq x hx) (hw x hx),mul_nonneg (hw x hx) h]
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  linarith only [he,ht,sq_sqrt hG,mul_nonneg (sqrt_nonneg (I G)) hr]

private theorem radial_last_iterate {α β c ζ σ ρ r g : ℝ} {j : ℕ} {z : ℕ → ℝ}
    (ha : 0 < α) (hc : 0 ≤ c) (hu : c < 1) (hz : 0 ≤ ζ) (hr : 0 ≤ r)
    (hg : 0 ≤ g) (hρ : 0 ≤ ρ) (hβ : α * exp (ζ*(j*c)) ≤ β)
    (hn : ∀ i ≤ j, 0 ≤ z i) (h₀ : z 0 ≤ σ)
    (hstep : ∀ i < j, z (i+1) ≤ (1+c*ζ)*z i + c*bandExponent α c i*(g+r) + c*ρ) :
    z j ≤ β * g + exp (ζ*(j*c)) * (α*r + σ + j*c*ρ) := by
  have hσ := (hn 0 (Nat.zero_le _)).trans h₀
  have hh := band_moment_z_iterate (B := (g+r)^2) ha hc hu hz (le_refl 0)
    zero_lt_one hσ hρ (le_refl j) hn (by simpa only [zero_mul,exp_zero,one_mul] using h₀)
    (by simpa only [zero_mul,exp_zero,one_mul,sqrt_sq (add_nonneg hg hr)] using hstep) j le_rfl
  simp only [zero_mul,exp_zero,one_mul,sqrt_sq (add_nonneg hg hr),mul_zero,zero_add] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hβ hg]

private theorem radial_last_initial {L α ε M : ℝ} {S V : Set E3} {f : E3 → ℝ}
    {P : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hL : 0 < L) (hs : embedded_surface S) (hp : proper_in S P₀)
    (hV : MeasurableSet V) (hVS : V ⊆ S) (hP : ∀ x ∈ V, ‖P x‖ ≤ L⁻¹)
    (hε : 0 ≤ ε) (hm : 0 < initialMass S α ε M) (hf : (∫ x in S, f x^2 ∂μ) = 1) :
    let Z := bandZ S (initialWeight S α ε M) α
    let Q := fun x => f x^2 * P x (Z x) (Z x)
    IntegrableOn Q V μ → √(∫ x in V, Q x ∂μ) ≤ √(L⁻¹)*ε := by
  intro Z Q hi
  have hi' : IntegrableOn (fun x => f x^2) S μ := by
    by_contra h'
    exact one_ne_zero (hf.symm.trans (integral_undef h'))
  have hf' : (∫ x in V, f x^2 ∂μ) ≤ 1 :=
    (setIntegral_mono_set hi' (Eventually.of_forall fun x => sq_nonneg (f x))
      (Eventually.of_forall fun _ h' => hVS h')).trans_eq hf
  have hcmp : (∫ x in V, Q x ∂μ) ≤ (∫ x in V, f x^2 ∂μ) * (L⁻¹*ε^2) := by
    rw [← integral_mul_const]
    refine setIntegral_mono_on hi ((hi'.mono_set hVS).mul_const _) hV ?_
    intro x hx
    have hz : ‖Z x‖ ≤ ε := initial_gradient hs (hVS hx) (hp.1 (hVS hx)).2 hε hm
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (sq_nonneg _)
    rw [← Real.norm_eq_abs,sq,← mul_assoc]
    exact ((P x (Z x)).le_opNorm _).trans (mul_le_mul
      (((P x).le_opNorm _).trans (mul_le_mul (hP x hx) hz (norm_nonneg _) (by positivity)))
      hz (norm_nonneg _) (by positivity))
  refine (sqrt_le_sqrt (hcmp.trans (mul_le_of_le_one_left (by positivity) hf'))).trans_eq ?_
  rw [sqrt_mul (by positivity),sqrt_sq hε]

/-- The measured operator and tested edge inequalities are required on the same core.
The exceptional set is that of the actual previous count. The field entering the
edge pairing is also the field entering the recurrence. -/
theorem radial_last_contraction {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    (hme : AEStronglyMeasurable e ((μ).restrict S))
    {δ : ℕ → ℝ} {k : ℝ → ℝ} {B J α c ζ β κ : ℝ} {j : ℕ}
    (h : bandNeighbors S) (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (hB : 0 ≤ B)
    (hk : Continuous k) (hsupp : Function.support k ⊆ Icc (-1) 1)
    (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hJ : 0 < J)
    (ha : 0 < α) (ha' : α ≤ 1) (hc₀ : 0 ≤ c) (hu : c < 1)
    (hz : 0 ≤ ζ) (hβ : α * exp (ζ*(j*c)) ≤ β) (hκ : 0 < κ) :
    ∀ᶠ M : ℝ in atTop, ∀ {ε b r : ℝ} {χ : E3 → ℝ},
    let W := bandIterate S α ε M δ k J c
    let θ := bandExponent α c
    let Φ := fun i => countPhi S (W i) k (θ i) (δ (i+1)*M) J
    let Z := fun i => bandZ S (W i) (θ i)
    let V := countCore S M δ j
    let d := relativeCurvatureRadius S
    let ν := fun x => gapBaseNormal S x x
    let P := fun x => joP F (x,ν x)
    let f := radialLastTest F N e (W j) χ (θ j) b
    let Γ := radialGamma F S N e (W j) (θ j)
    let T := fun x => f x^2 * d x^(-2:ℝ)
    let Q := fun A : E3 → E3 => fun x => f x^2 * P x (A x) (A x)
    let I := fun g : E3 → ℝ => ∫ x in V, g x ∂μ
    let z := fun i => √(I (Q (Z i)))
    let ρ := κ*(1+√(I T)) + √(2*L⁻¹*(κ^2*I T + κ^2))
    let Y := radialWeighted F N (fun x => fluxOrientedFrame (N x) (e x)) f
    (∀ i < j, 0 < countNormalizer (countCore S M δ (i+1)) (W i) (Φ i) c) →
    (∀ i ≤ j, (∀ x ∈ countDomain S M δ i, 0 < W i x) ∧
      bandRegular E3 S (countDomain S M δ i) (W i)) →
    (∀ i < j, ∀ x ∈ countDomain S M δ i, d x * ‖Z i x‖ ≤ B) →
    (∀ x ∈ S, x ∉ V → χ =ᶠ[𝓝[S] x] fun _ => 0) →
    ContinuousOn f S → HasCompactSupport (S.domRestrict f) → IntegrableOn T V μ →
    0 ≤ ε → 0 < initialMass S α ε M → (∫ x in S, f x^2 ∂μ) = 1 → 0 ≤ r →
    (∀ i < j, ∃ (H A : E3 → E3) (q : E3 → ℝ),
      let g := scaledKernel k (δ (i+1)*M) J
      let t := bandLength (δ (i+1)*M)
      let E := bandExceptional S (W i) (θ i) (δ (i+1)*M) J
      let O := Q (fun x => Z i x - c • H x)
      let D := fun x => f x^2 * q x
      let R := fun x => f x^2 * P x (A x) (Γ x)
      (∀ x ∈ V, ∀ p n s a, bandFrame S M δ i x p n s a →
        let l := fun y => a y x
        let m := fun y => bandMass (W i) (p x) (n x) (l y)
        let Z' := fun y => svProj (ν x) (Z i (bandHit p n a y x))
        let Y' := fun y => bandRaise x (bandHeightForm p a x y)
        H x = (∫ u, bandH g (θ i) s l m t Z' u ∂biasMeasure) ∧
        A x = (∫ u, bandA g (θ i) s 0 l m t Y' u ∂biasMeasure) ∧
        q x = (∫ u, bandA g (θ i) s 0 l m t (fun y => P x (Y' y) (Y' y)) u ∂biasMeasure)) ∧
      IntegrableOn (Q (Z i)) V μ ∧ IntegrableOn O V μ ∧
      IntegrableOn D V μ ∧ IntegrableOn R V μ ∧
      √(I O) ≤ (1+c*ζ)*z i + c*κ*(1+√(I T)) ∧
      (∫⁻ x in V ∩ E, ENNReal.ofReal (T x) ∂μ) ≤ ENNReal.ofReal (κ^2) ∧
      I D ≤ I R + r^2/2) →
      ∃ (hY : MemLp (Y Γ) 2 ((μ).restrict S))
        (hX : MemLp (Y (radialX F S N e)) 2 ((μ).restrict S)),
        ‖hY.toLp _ - θ j • hX.toLp _‖ ≤
          β * ‖hY.toLp _‖ + exp (ζ*(j*c)) * (α*r + √(L⁻¹)*ε + j*c*ρ) := by
  filter_upwards [band_moment_z_point hs hp h hd hstep j hB hκ hk hsupp hk₀ hone hJ,
    eventually_ge_atTop (0:ℝ)] with M hpt hM
  intro ε b r χ W θ Φ Z V d ν P f Γ T Q I z ρ Y hnorm hreg hgrad hz' hfc hk' hiT hε hmass hunit hr hdata
  have hV := count_core_measurable hs hp M δ j
  have hVS : V ⊆ S := fun _ hx => hx.1.1
  have hcut (x) (hx : x ∈ S) (hx' : x ∉ countDomain S M δ j) :=
    hz' x hx (fun h' => hx' (count_core_subset S M δ j h'))
  obtain ⟨hw,hreg'⟩ := hreg j le_rfl
  obtain ⟨hY,hX,hiΓ,hiZ,hΓ,hZ⟩ := radial_last_norms hL hh hf hell hs hp hc hn he hγ hme
    hw hreg' hcut (θ j) b hfc hk'
  refine ⟨hY,hX,?_⟩
  have hQ : (fun (A : E3 → E3) x =>
      radialLastTest F N e (W j) χ (θ j) b x^2 * ⟪fluxIntrinsicTensor F S x (A x),A x⟫) = Q := by
    funext A x
    rw [fluxIntrinsicTensor,fluxTensor,toDual_symm_apply]
  have hQ' (A : E3 → E3) : (∫ x in S, Q A x ∂μ) = I (Q A) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_gap_surface hs) hVS ?_
    intro x hx
    have hc' : χ x = 0 := (hz' x hx.1 hx.2).self_of_nhdsWithin hx.1
    simp [Q,f,radialLastTest,hc']
  rw [hQ] at hiΓ hiZ hΓ hZ
  change IntegrableOn (Q Γ) S μ at hiΓ
  change IntegrableOn (Q (Z j)) S μ at hiZ
  change ‖hY.toLp (Y Γ)‖ = √(∫ x in S, Q Γ x ∂μ) at hΓ
  change ‖hY.toLp (Y Γ) - θ j • hX.toLp (Y (radialX F S N e))‖ =
    √(∫ x in S, Q (Z j) x ∂μ) at hZ
  rw [hΓ,hZ,hQ' Γ,hQ' (Z j)]
  have hT (x) (_ : x ∈ V) : 0 ≤ T x :=
    mul_nonneg (sq_nonneg _) (rpow_nonneg (div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) _)
  have hm : 0 ≤ I T := setIntegral_nonneg hV hT
  have hi (i) (hi' : i ≤ j) : IntegrableOn (Q (Z i)) V μ := by
    rcases hi'.eq_or_lt with rfl | h'
    · exact hiZ.mono_set hVS
    obtain ⟨_,_,_,_,hi₀,_⟩ := hdata i h'
    exact hi₀
  have h₀ : z 0 ≤ √(L⁻¹)*ε := by
    have hZ₀ : Z 0 = bandZ S (initialWeight S α ε M) α := by
      simp only [Z,W,θ,bandIterate,bandExponent,pow_zero,mul_one]
    have hi₀ := hi 0 (Nat.zero_le _)
    unfold z
    rw [hZ₀] at hi₀ ⊢
    refine radial_last_initial (P := P) hL hs hp hV hVS ?_ hε hmass hunit hi₀
    intro x hx
    have hx' := (hp.1 (hVS hx)).1
    have hν := norm_gapBaseNormal hs (hVS hx)
    exact radial_last_tensor hL (hf x hx' _ (norm_ne_zero_iff.mp
      (hν.trans_ne one_ne_zero))) (hell x hx' _ hν).2.1
  refine radial_last_iterate (z := z) ha hc₀ hu hz hr (sqrt_nonneg _)
    (by unfold ρ; positivity) hβ (fun _ _ => sqrt_nonneg _) h₀ ?_
  intro i hi'
  obtain ⟨H,A,q,hval,_,hiO,hiD,hiR,hop,hrare,htest⟩ := hdata i hi'
  let E := bandExceptional S (W i) (θ i) (δ (i+1)*M) J
  let w := fun x => f x^2
  have hw' (x) (_ : x ∈ V) : 0 ≤ w x := sq_nonneg _
  have hθ : θ i ∈ Ioc (0:ℝ) 1 := ⟨mul_pos ha (pow_pos (sub_pos.mpr hu) _),
    (mul_le_of_le_one_right ha.le (pow_le_one₀ (sub_pos.mpr hu).le
      (sub_le_self 1 hc₀))).trans ha'⟩
  have hsub (x) (hx : x ∈ V) : x ∈ countDomain S M δ (i+1) :=
    (band_rare_nesting hd hstep hM hi' hx.1
      (hx.2.resolve_left (Nat.zero_lt_of_lt hi').ne').le).2.2
  have hg (x) (hx : x ∈ V) : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν x) :=
    hf x (hp.1 (hVS hx)).1 _ (norm_ne_zero_iff.mp
      ((norm_gapBaseNormal hs (hVS hx)).trans_ne one_ne_zero))
  have hell' (x) (hx : x ∈ V) := hell x (hp.1 (hVS hx)).1 _ (norm_gapBaseNormal hs (hVS hx))
  have hpoint (x) (hx : x ∈ V) := hpt i (Finset.mem_range.mpr hi') hθ
    (hreg i hi'.le).1 (hreg i hi'.le).2 (hgrad i hi') (hnorm i hi') x (hsub x hx)
    F L⁻¹ (H x) (A x) (q x) (hg x hx) (hh x) (radial_last_tensor hL (hg x hx) (hell' x hx).2.1)
    (fun v hv => (mul_nonneg hL.le (sq_nonneg _)).trans ((hell' x hx).2.2 v hv)) (hval x hx)
  have henter := radial_last_square_bound (P := P) (Γ := Γ) (A := A) (q := q)
    hV hr hw' (fun x hx => (hpoint x hx).1) (fun x hx => joP_symmetric (hg x hx) _ _)
    (fun x hx => (hpoint x hx).2.1) hiD hiR (hiΓ.mono_set hVS) htest
  have hrec := band_moment_z_norm (B := E) (w := w) (T := T) (Y := fun x => w x*q x)
    (P := P) (Z := Z (i+1)) (X := fun x => Z i x - c • H x) (A := A) (e := κ)
    hV (inv_nonneg.mpr hL.le) hc₀ hθ.1.le (sq_nonneg κ) hw' hT
    (fun x hx => mul_le_mul_of_nonneg_left (hpoint x hx).2.1 (hw' x hx)) (by
      intro x hx
      obtain ⟨h₁,_,D,h₂,h₃⟩ := hpoint x hx
      refine ⟨h₁,D,h₂,(mul_le_mul_of_nonneg_left h₃ (hw' x hx)).trans_eq ?_⟩
      by_cases h' : x ∈ E
      · rw [indicator_of_mem h',indicator_of_mem h']
        unfold T w
        ring
      rw [indicator_of_notMem h',indicator_of_notMem h']
      unfold T w
      ring)
    (hi _ hi') hiO hiD hiT hrare
  have hmul := mul_le_mul_of_nonneg_left henter (mul_nonneg hc₀ hθ.1.le)
  unfold ρ
  exact hrec.trans ((add_le_add_left (add_le_add hop hmul) _).trans_eq (by ring))

/-- The extra moment on the last band gives a uniform common bound for
the inverse square in the operator and exceptional-set estimates. -/
theorem radial_last_inverse_square {S V : Set E3} {f : E3 → ℝ} {η : ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hV : V ⊆ S)
    (hf : ContinuousOn f S) (hη : 0 ≤ η) :
    let d := relativeCurvatureRadius S
    let T := fun x => f x^2 * d x^(-2:ℝ)
    let G := fun x => f x^2 * d x^(-(2+η))
    IntegrableOn G S μ → IntegrableOn T V μ ∧ (∫ x in V, T x ∂μ) ≤ ∫ x in S, G x ∂μ := by
  intro d T G hi
  have hS := measurableSet_gap_surface hs
  have hx₀ (x) (hx : x ∈ S) : 0 < ‖x‖ := norm_pos_iff.mpr (hp.1 hx).2
  have hd (x) (hx : x ∈ S) : 0 < d x :=
    div_pos (cappedRadius_pos hs (by have := hx₀ x hx; positivity) hx) (hx₀ x hx)
  have hc : ContinuousOn T S := (hf.pow 2).mul
    ((initial_radius_continuous hs hp).rpow_const (fun x hx => .inl (hd x hx).ne'))
  have hT (x) : 0 ≤ T x := mul_nonneg (sq_nonneg _)
    (rpow_nonneg (div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) _)
  have hcmp (x) (hx : x ∈ S) : T x ≤ G x := by
    have hu : d x ≤ 1 := (div_le_one (hx₀ x hx)).mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans
        (by linarith only [hx₀ x hx]))
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge (hd x hx) hu (by linarith only [hη])) (sq_nonneg _)
  have hiT : IntegrableOn T S μ := by
    refine hi.mono' (hc.aestronglyMeasurable hS) ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_of_nonneg (hT x)]
    exact hcmp x hx
  exact ⟨hiT.mono_set hV,(setIntegral_mono_set hiT (Eventually.of_forall hT)
    (Eventually.of_forall fun _ h => hV h)).trans (setIntegral_mono_on hiT hi hS hcmp)⟩

/-- Choose the operator tolerance at fixed step count. The target error d
can be any positive number. The tolerances for the initial and edge costs
can already be fixed from α and β, before the step count is known. -/
theorem radial_last_budget {L K α β d : ℝ} (hL : 0 < L) (hK : 0 ≤ K) (ha : 0 < α)
    (hu : α ≤ 1) (hb : 0 < β) (hd : 0 < d) :
    let t := d/(3*(β/α))
    0 < t ∧ ∀ {j : ℕ} {c ζ : ℝ}, 0 ≤ c → α * exp (ζ*(j*c)) ≤ β →
    ∃ κ : ℝ, 0 < κ ∧ ∀ {r σ m : ℝ}, r ≤ t → σ ≤ t → m ≤ K →
      let ρ := κ*(1+√m) + √(2*L⁻¹*(κ^2*m + κ^2))
      exp (ζ*(j*c)) * (α*r + σ + j*c*ρ) ≤ d := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  refine ⟨ht,?_⟩
  intro j c ζ hc hβ
  let B := (1+√K)+√(2*L⁻¹*(K+1))
  have hB : 0 ≤ B := by unfold B; positivity
  let κ := t/(j*c*B+1)
  have hκ : 0 < κ := by unfold κ; positivity
  refine ⟨κ,hκ,?_⟩
  intro r σ m hr hσ hm ρ
  have hρ : ρ ≤ κ*B := by
    unfold ρ B
    rw [mul_add κ (1+√K)]
    refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right (sqrt_le_sqrt hm) _) hκ.le) ?_
    rw [show κ*√(2*L⁻¹*(K+1)) = √(κ^2*(2*L⁻¹*(K+1))) by
      rw [sqrt_mul (sq_nonneg _),sqrt_sq hκ.le]]
    apply sqrt_le_sqrt
    exact (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hm
      (sq_nonneg κ)) _) (by positivity : 0 ≤ 2*L⁻¹)).trans_eq (by ring)
  have hcost : j*c*ρ ≤ t := by
    have hk : κ * (j*c*B+1) = t := div_mul_cancel₀ _ (by positivity)
    linarith only [hk,hκ,mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ j*c)]
  have he : exp (ζ*(j*c)) ≤ β/α := (le_div_iff₀' ha).mpr hβ
  have hsum : α*r + σ + j*c*ρ ≤ 3*t := by
    have hr' := (mul_le_mul_of_nonneg_left hr ha.le).trans (mul_le_of_le_one_left ht.le hu)
    linarith only [hr',hσ,hcost]
  refine (mul_le_mul_of_nonneg_left hsum (exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_)
  rw [← mul_assoc,mul_comm (β/α)]
  exact mul_div_cancel₀ _ (by positivity)

/-- The quadratic budget suffices for the error in the radial application. -/
theorem radial_last_budget_small {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 0)) :
    (fun i => (θ i)^2) =o[atTop] θ := by
  simpa only [one_mul,sq] using
    ((isLittleO_one_iff ℝ).mpr hθ).mul_isBigO (isBigO_refl θ atTop)

end RemovableSingularityLean.StableRemoval
