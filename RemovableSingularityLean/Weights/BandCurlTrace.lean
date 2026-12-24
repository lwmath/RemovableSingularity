/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlOrientation
public import RemovableSingularityLean.Weights.BandLabelMass
public import RemovableSingularityLean.Weights.BandMomentFieldGlue
public import RemovableSingularityLean.Weights.BandMomentFieldEnergy
import RemovableSingularityLean.Weights.BandStep
import RemovableSingularityLean.Weights.BandMomentFluxLocal
import RemovableSingularityLean.Weights.BandMomentLipTest
import RemovableSingularityLean.Weights.BandMomentRay
import RemovableSingularityLean.Weights.BandRetract
import RemovableSingularityLean.Weights.BandPullback
import RemovableSingularityLean.OneSidedCurvature.TubeProductLip
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The field and curl in physical units

§7. The rotated pairing annihilates both normal components.
Reversing the normal changes the sign of the whole sum. The absolute
value therefore agrees with that in the physical edge estimate.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set LocalGeometry OneSidedCurvature InnerProductSpace OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {S : Set E3} {x : E3} {p n : E3 → E3} {M θ T L : ℝ} {δ : ℕ → ℝ} {i : ℕ}
  {F : E3 → E3 → ℝ} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {W : E3 → ℝ} {k : ℝ → ℝ}

private theorem band_curl_proj (ν v w : E3) :
    bandCurlPair ν (svProj ν v) (svProj ν w) = bandCurlPair ν v w := by
  have H : bandCurlPair ν ν w = 0 := by
    rw [band_curl_pair,show tubeCross ν ν = 0 by simp [tubeCross,cross_self],
      neg_zero,inner_zero_left]
  change bandCurlPair ν (svProj ν v) (w - ⟪ν,w⟫ • ν) = _
  rw [map_sub,map_smul,smul_eq_mul,band_curl_normal,mul_zero,sub_zero]
  change bandCurlPair ν (v - ⟪ν,v⟫ • ν) w = _
  rw [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,H,mul_zero,sub_zero]

private theorem band_curl_scale (x ν : E3) (h w : E3 → ℝ) :
    ‖x‖^2 * bandCurlPair ν (bandTangent ν (fun z => Real.log (h z)) x)
      (bandTangent ν w x) =
    bandCurlPair ν (bandRaise x (fderiv ℝ (fun z => Real.log (h z)) x))
      (bandRaise x (fderiv ℝ w x)) := by
  let v := (toDual ℝ E3).symm (fderiv ℝ (fun z => Real.log (h z)) x)
  let u := (toDual ℝ E3).symm (fderiv ℝ w x)
  change ‖x‖^2 * bandCurlPair ν (svProj ν v) (svProj ν u) =
    bandCurlPair ν (‖x‖ • v) (‖x‖ • u)
  rw [band_curl_proj,map_smul (bandCurlPair ν),smul_apply,smul_eq_mul,map_smul,smul_eq_mul,
    ← mul_assoc,sq]

private theorem band_curl_flip (ν v w : E3) :
    bandCurlPair (-ν) v w = -bandCurlPair ν v w := by
  rw [band_curl_pair,band_curl_pair,← tubeCrossL_apply,map_neg,neg_apply,tubeCrossL_apply,
    neg_neg,inner_neg_left,neg_neg]

theorem band_curl_trace (hf : bandFrame S M δ i x p n s a) (hx : 0 < ‖x‖)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hk : Continuous k) (hi : Integrable k) (hs : Function.support k ⊆ Iic L)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (hT : 0 < T) (hk0 : ∀ v, 0 ≤ k v)
    {n₀ : E3 → E3} (hn : gapBaseNormal S x x = n₀ x ∨ gapBaseNormal S x x = -n₀ x)
    {E D : ℝ} :
    let ν := gapBaseNormal S x x
    let c := bandLabelAverage s W p n a k θ T
    let h := bandHeight p a
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let m := fun y => bandMass W (p x) (n x) (a y x)
    let V := ∑ y ∈ s with y ≠ 0, bandHeightField S (h y) (c y) x
    let R := ∑ y ∈ s with y ≠ 0, bandCurlDensity S n₀ (h y) (c y) x
    |(∑ y ∈ s with y ≠ 0, -bandCurlPair ν (Y y) (bandRaise x (fderiv ℝ (c y) x))) + E| ≤ D →
      ‖x‖ • V = svProj ν (∫ u, bandA k θ s 0 (fun y => a y x) m T Y u ∂biasMeasure) ∧
        |‖x‖^2 * R| ≤ |E| + D := by
  intro ν c h Y m V R hcoeff
  constructor
  · have hav : (∑ y ∈ s with y ≠ 0, c y x • Y y) =
        ∫ u, bandA k θ s 0 (fun y => a y x) m T Y u ∂biasMeasure :=
      band_label_sum hf hw hk hi hs hone hθ hT hk0 Y
    rw [← hav,map_sum]
    unfold V
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hy
    have hY : (‖x‖ / h y x) • bandTangent ν (h y) x = svProj ν (Y y) :=
      (band_height_tangent hf hx hy hne ν).2.2
    rw [map_smul,← hY,bandHeightField,smul_smul,smul_smul,← mul_div_assoc,
      ← mul_div_assoc,mul_comm ‖x‖]
  let B := ∑ y ∈ s with y ≠ 0, -bandCurlPair ν (Y y) (bandRaise x (fderiv ℝ (c y) x))
  have hs₀ : |‖x‖^2 * R| = |B| := by
    unfold B R
    rw [Finset.mul_sum]
    rcases hn with h₁|h₁
    · rw [Finset.sum_neg_distrib,abs_neg]
      apply congrArg abs
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold bandCurlDensity
      rw [← h₁]
      exact band_curl_scale x ν (h y) (c y)
    · apply congrArg abs
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold bandCurlDensity
      rw [← neg_eq_iff_eq_neg.mpr h₁,band_curl_flip,mul_neg]
      exact congrArg Neg.neg (band_curl_scale x ν (h y) (c y))
  rw [hs₀]
  calc
    |B| = |(B + E) - E| := by rw [add_sub_cancel_right]
    _ ≤ |B + E| + |E| := abs_sub _ _
    _ ≤ D + |E| := add_le_add_left hcoeff _
    _ = _ := add_comm _ _

open IntrinsicFlux Metric Topology

local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)})

variable {d U H α : E3 → ℝ} {Y : E3 → E3} {K : ℝ}

/-- The counting domain itself is a relatively open window. -/
theorem band_curl_count_test (hs : embedded_surface S) (hp : proper_in S P₀)
    (hF : ∀ x ∈ S, ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x))
    (hh : ∀ x ∈ S, ∀ z (t : ℝ), F x (t • z) = |t| * F x z) :
    let I := countDomain S M δ (i+1)
    let L := fun x => fluxIntrinsicTensor F S x (Y x)
    (∀ A ⊆ I, IsCompact A → IntegrableOn d A μ) →
    (∀ ψ : E3 → ℝ, ContDiff ℝ 1 ψ → IsCompact (S ∩ tsupport ψ) → S ∩ tsupport ψ ⊆ I →
      let f := fun x => ψ x * d x
      let g := fun x => ⟪L x,gapBaseGradient S ψ x⟫
      IntegrableOn f S μ ∧ IntegrableOn g S μ ∧ (∫ x in S, f x ∂μ) = ∫ x in S, g x ∂μ) →
    ∀ ψ : E3 → ℝ, (∃ C, LipschitzOnWith C ψ I) → HasCompactSupport (I.domRestrict ψ) →
      let f := fun x => ψ x * d x
      let g := fun x => ⟪L x,gapBaseGradient S ψ x⟫
      IntegrableOn f I μ ∧ IntegrableOn g I μ ∧ (∫ x in I, f x ∂μ) = (∫ x in I, g x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict I, DifferentiableWithinAt ℝ ψ S x := by
  intro I L hD ht ψ hl hk f g
  choose O ho hc hu using fun x : I => band_moment_open hs hp x.property
  let V := (⋃ x, O x) ∩ P₀
  have hv : IsOpen V := (isOpen_iUnion ho).inter (isOpen_ball.sdiff isClosed_singleton)
  have he : S ∩ V = I := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := mem_iUnion.mp hx.2.1
      exact hu y ⟨hx.1,hy⟩
    intro hx
    exact ⟨hx.1.1,mem_iUnion.mpr ⟨⟨x,hx⟩,hc ⟨x,hx⟩⟩,hp.1 hx.1.1⟩
  have hv' : V ⊆ P₀ := inter_subset_right
  have hL := band_moment_flux_local (V := Y) hs hp hv hv' hF hh
    (fun u hu hc hsub => (ht u hu hc (hsub.trans he.subset)).2.1)
  have htest := band_moment_lip_test (V := Y) (F := F) (D := d) hs hp hv hv' ψ
    (by rwa [he]) (by rwa [he]) (fun A hA => hD A (hA.trans he.subset))
    (fun A hA hc => (hL A hA hc).norm) (fun u hu hc hA => ht u hu hc (hA.trans he.subset))
  change IntegrableOn f (S ∩ V) μ ∧ IntegrableOn g (S ∩ V) μ ∧
    (∫ x in S ∩ V, f x ∂μ) = (∫ x in S ∩ V, g x ∂μ) at htest
  rw [he] at htest
  refine ⟨htest.1,htest.2.1,htest.2.2,?_⟩
  obtain ⟨C,hC⟩ := hl
  rw [← he] at hC ⊢
  have hloc : LocallyLipschitzOn (S ∩ V) ψ :=
    fun _ _ => ⟨C,S ∩ V,self_mem_nhdsWithin,hC⟩
  filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).inter hv.measurableSet),
    band_moment_test_diff (hs.inter_open hv) hloc] with x hx hd
  exact (differentiableWithinAt_inter (hv.mem_nhds hx.2)).mp hd

theorem band_curl_test_square {f : E3 → ℝ} (hs : embedded_surface S)
    (hx : x ∈ S) (hx' : 0 < ‖x‖) (hf : DifferentiableWithinAt ℝ f S x) (Y : E3) :
    ⟪fluxIntrinsicTensor F S x Y,gapBaseGradient S (f * f) x⟫ =
      2 * f x * joP F (x,gapBaseNormal S x x) Y (gapBaseGradient S f x) := by
  obtain ⟨p,hpx,_,hm,_,hdp⟩ := band_retract hs hx hx'
  have he (u : E3 → ℝ) (hu : DifferentiableWithinAt ℝ u S x) :
      HasFDerivAt (fun z => u (p z)) (innerSL ℝ (gapBaseGradient S u x)) x := by
    have H := band_pullback_proj hs hdp.differentiableAt hm (f := u)
      (by rwa [hpx]) (by rw [hpx,hdp.fderiv])
    rwa [hpx] at H
  have H := he f hf
  have h := DFunLike.congr_fun ((he _ (hf.mul hf)).unique (H.mul H)) (fluxIntrinsicTensor F S x Y)
  rw [add_apply,smul_apply,smul_eq_mul,hpx] at h
  change ⟪gapBaseGradient S (f*f) x,fluxIntrinsicTensor F S x Y⟫ =
    f x * ⟪gapBaseGradient S f x,fluxIntrinsicTensor F S x Y⟫ +
    f x * ⟪gapBaseGradient S f x,fluxIntrinsicTensor F S x Y⟫ at h
  rw [real_inner_comm,h,real_inner_comm (fluxIntrinsicTensor F S x Y),
    fluxIntrinsicTensor,fluxTensor,toDual_symm_apply]
  ring

theorem band_curl_test_bound (P : E3 →L[ℝ] E3 →L[ℝ] ℝ) (Y G : E3)
    {f R d A Q u C : ℝ} (hp : ∀ v, 0 ≤ P v v) (hs : P G Y = P Y G)
    (he : f ≠ 0 → P (R • Y) (R • Y) ≤ A ∧ -C ≤ Q) :
    f^2*u ≤ (R^2*P G G + f^2*(C+|R^2*d-A-Q-u|)) + R^2*(f^2*d - 2*f*P Y G) := by
  by_cases hf : f = 0
  · simpa only [hf,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero,
      sub_zero,add_zero] using mul_nonneg (sq_nonneg R) (hp G)
  obtain ⟨ha,hq⟩ := he hf
  have h := hp (G - f • Y)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hs] at h
  simp only [map_smul,smul_apply,smul_eq_mul] at ha
  linarith only [mul_nonneg (sq_nonneg R) h,mul_le_mul_of_nonneg_left ha (sq_nonneg f),
    mul_le_mul_of_nonneg_left hq (sq_nonneg f),
    mul_le_mul_of_nonneg_left (neg_le_abs (R^2*d-A-Q-u)) (sq_nonneg f)]

/-- §7. The square of the test pairs with the very
same divergence. Complete the square in the P form to absorb the
field energy into the favorable average of squares. -/
theorem band_curl_switch_test (hs : embedded_surface S) (hp : proper_in S P₀)
    (hF : ∀ x ∈ S, ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x))
    (hP : ∀ x ∈ S, ∀ v, 0 ≤ joP F (x,gapBaseNormal S x x) v v)
    (hK : 0 ≤ K) (hm : Measurable U) :
    let I := countDomain S M δ (i+1)
    let D := relativeCurvatureRadius S
    let P := fun x => joP F (x,gapBaseNormal S x x)
    let L := fun x => fluxIntrinsicTensor F S x (Y x)
    (∀ x ∈ I, 0 ≤ U x ∧ U x ≤ K / D x^2) →
    (∀ ψ : E3 → ℝ, (∃ C, LipschitzOnWith C ψ I) → HasCompactSupport (I.domRestrict ψ) →
      let f := fun x => ψ x * d x
      let g := fun x => ⟪L x,gapBaseGradient S ψ x⟫
      IntegrableOn f I μ ∧ IntegrableOn g I μ ∧ (∫ x in I, f x ∂μ) = (∫ x in I, g x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict I, DifferentiableWithinAt ℝ ψ S x) →
    (∀ x ∈ I, ∀ R C q : ℝ, 0 < R → 0 ≤ C → -C ≤ R^2*q →
      P x (R • Y x) (R • Y x) ≤ (R/‖x‖)^2 * H x ∧ -C ≤ α x * (R^2*q)) →
    ∀ (f q : E3 → ℝ) (R C : ℝ), 0 < R → 0 ≤ C →
      (∃ b, LipschitzOnWith b f I) → HasCompactSupport (I.domRestrict f) →
      (∀ x ∈ I, f x ≠ 0 → -C ≤ R^2 * q x) →
      let u := fun x => (R/‖x‖)^2 * U x
      let r := fun x => R^2*d x - (R/‖x‖)^2 * H x - α x*(R^2*q x) - u x
      let G := fun x => R^2 * P x (gapBaseGradient S f x) (gapBaseGradient S f x) +
        f x^2 * (C + |r x|)
      let A := fun x => f x^2 * u x
      let B := fun x => A x * (D x^2 * U x)
      IntegrableOn G I μ → IntegrableOn A I μ ∧ IntegrableOn B I μ ∧
        (∫ x in I, A x ∂μ) ≤ (∫ x in I, G x ∂μ) ∧
        (∫ x in I, B x ∂μ) ≤ K * (∫ x in I, G x ∂μ) := by
  intro I D P L hU ht hE f q R C hR hC hf hk hq u r G A B hG
  have hd := (ht f hf hk).2.2.2
  obtain ⟨b,hb⟩ := hf
  obtain ⟨hk',hf'⟩ := (tube_product_lip (v := f) hk ⟨b,hb⟩
    (fun _ _ => ⟨univ,univ_mem,b,hb.mono inter_subset_left⟩)).1
  obtain ⟨h₁,h₂,he,_⟩ := ht (f * f) hf' hk'
  let a := fun x => (f*f) x * d x
  let g := fun x => ⟪L x,gapBaseGradient S (f*f) x⟫
  let T := fun x => G x + R^2 * (a x - g x)
  have hi : IntegrableOn T I μ := hG.add ((h₁.sub h₂).const_mul _)
  have hI : MeasurableSet I := count_domain_measurable hs hp M δ (i+1)
  have ha (x) (hx : x ∈ I) : 0 ≤ A x :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hU x hx).1)
  have hA : AEMeasurable A ((μ).restrict I) :=
    ((hb.continuousOn.aemeasurable hI).pow_const (2:ℕ)).mul
      (((measurable_const.div measurable_norm).pow_const (2:ℕ)).mul hm).aemeasurable
  have hle : ∀ᵐ x ∂(μ).restrict I, A x ≤ T x := by
    filter_upwards [hd,ae_restrict_mem hI] with x hdx hx
    have hc := band_curl_test_square (F := F) hs hx.1.1 hx.1.2.1 hdx (Y x)
    unfold T g L a
    rw [hc,Pi.mul_apply,← sq]
    exact band_curl_test_bound (P x) (Y x) (gapBaseGradient S f x)
      (hP x hx.1.1) (joP_symmetric (hF x hx.1.1) _ _) (fun h => hE x hx R C (q x) hR hC (hq x hx h))
  have hiA : IntegrableOn A I μ := by
    apply hi.mono' hA.aestronglyMeasurable
    filter_upwards [hle,ae_restrict_mem hI] with x h hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (ha x hx)]
  have heA : (∫ x in I, A x ∂μ) ≤ (∫ x in I, G x ∂μ) := by
    refine (integral_mono_ae hiA hi hle).trans_eq ?_
    unfold T
    have hΔ : IntegrableOn (fun x => a x - g x) I μ := h₁.sub h₂
    have h₁' : IntegrableOn a I μ := h₁
    have h₂' : IntegrableOn g I μ := h₂
    have he' : (∫ x in I, a x ∂μ) = ∫ x in I, g x ∂μ := he
    rw [integral_add hG (hΔ.const_mul (R^2)),integral_const_mul,
      integral_sub h₁' h₂',he',sub_self,mul_zero,add_zero]
  have hD : AEMeasurable D ((μ).restrict I) :=
    ((initial_radius_continuous hs hp).mono (show I ⊆ S from fun _ hx => hx.1.1)).aemeasurable hI
  have hB := hA.mul ((hD.pow_const (2:ℕ)).mul hm.aemeasurable)
  have hB' : ∀ᵐ x ∂(μ).restrict I, B x ≤ K * A x := by
    filter_upwards [ae_restrict_mem hI] with x hx
    have hpos : 0 < D x := div_pos (cappedRadius_pos hs (by
      have := hx.1.2.1
      positivity) hx.1.1) hx.1.2.1
    have hK' := (le_div_iff₀' (sq_pos_of_pos hpos)).mp (hU x hx).2
    exact (mul_le_mul_of_nonneg_left hK' (ha x hx)).trans_eq (mul_comm _ _)
  have hiB : IntegrableOn B I μ := by
    apply (hiA.const_mul K).mono' hB.aestronglyMeasurable
    filter_upwards [hB',ae_restrict_mem hI] with x h hx
    have hpos : 0 ≤ B x := mul_nonneg (ha _ hx) (mul_nonneg (sq_nonneg _) (hU _ hx).1)
    change ‖B x‖ ≤ K * A x
    rwa [Real.norm_eq_abs,abs_of_nonneg hpos]
  refine ⟨hiA,hiB,heA,(integral_mono_ae hiB (hiA.const_mul K) hB').trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left heA hK

end RemovableSingularityLean.Weights
