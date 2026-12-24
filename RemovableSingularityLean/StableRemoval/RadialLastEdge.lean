/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialLastBand
public import RemovableSingularityLean.Weights.BandCurlTrace
public import RemovableSingularityLean.Weights.BandCubeGlobalEdge
import RemovableSingularityLean.Weights.BandCubeContinuous
import RemovableSingularityLean.Weights.BandSwitchTensor
import RemovableSingularityLean.Weights.BandMomentPotential
import RemovableSingularityLean.LocalGeometry.ChartBounds
import RemovableSingularityLean.LocalGeometry.ChartHessian
import RemovableSingularityLean.Weights.BandCubeRayMeasurable
import RemovableSingularityLean.Weights.BandMomentMixedMeasure
import RemovableSingularityLean.Weights.BandMomentResidualSum
import RemovableSingularityLean.Weights.BandMomentZSquare
import RemovableSingularityLean.Weights.BandRareLater
import RemovableSingularityLean.Weights.BandHeightTangent
import RemovableSingularityLean.Weights.BandMomentZPoint
import RemovableSingularityLean.Weights.InitialRadius
import RemovableSingularityLean.OneSidedCurvature.TubeProductLip
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.LocalGeometry.JOTangent
import RemovableSingularityLean.Weights.BandRetract
import RemovableSingularityLean.IntrinsicFlux.FluxBranchSmooth
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the edge equation in the last probability measure

§7. The physical vector in the weak identity is the
tangential projection of the averaged field divided by the radius.
Its normal component disappears in the Hessian. The radial measure
supplies the other factor of radius in the logarithmic derivative.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Real
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights OrderedLine
open scoped ContDiff RealInnerProductSpace ENNReal

local notation "P₀" => (ball (0 : E3) 1 \ {(0:E3)} : Set E3)
local notation "μ" => surfaceMeasure E3
local notation "ν₀" => radialMeasure

private theorem radial_last_edge_support {S V I : Set E3} {f : E3 → ℝ}
    (hv : V ⊆ I) (hi : I ⊆ S) (hk : HasCompactSupport (S.domRestrict f))
    (hz : ∀ x ∈ S, x ∉ V → f =ᶠ[𝓝[S] x] fun _ => 0) :
    HasCompactSupport (I.domRestrict f) := by
  let k := (Subtype.val : S → E3) '' tsupport (S.domRestrict f)
  have hc : IsCompact k := hk.isCompact.image continuous_subtype_val
  have hsub : k ⊆ I := by
    rintro _ ⟨x,hx,rfl⟩
    refine hv (Classical.byContradiction fun h => ?_)
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
    have hh : Tendsto (Subtype.val : S → E3) (𝓝 x) (𝓝[S] x.val) :=
      (map_nhds_subtype_val x).le
    exact hh.eventually (hz x x.property h)
  have hK : IsCompact ((Subtype.val : I → E3) ⁻¹' k) := by
    rw [Subtype.isCompact_iff,Subtype.image_preimage_val,inter_eq_right.mpr hsub]
    exact hc
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  exact ⟨⟨x,hi x.property⟩,subset_tsupport (S.domRestrict f) hx,rfl⟩

theorem radial_last_edge_test {S V : Set E3} {i : ℕ} {M : ℝ} {δ : ℕ → ℝ}
    {F : E3 → E3 → ℝ} {A : E3 → E3} {f d : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hF : ∀ x ∈ S, ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x))
    (hh : ∀ x ∈ S, ∀ z (t : ℝ), F x (t • z) = |t| * F x z)
    (hv : MeasurableSet V) (hl : ∃ L, LipschitzOnWith L f S)
    (hk : HasCompactSupport (S.domRestrict f))
    (hz : ∀ x ∈ S, x ∉ V → f =ᶠ[𝓝[S] x] fun _ => 0) :
    let I := countDomain S M δ (i+1)
    let ν := fun x => gapBaseNormal S x x
    let P := fun x => joP F (x,ν x)
    let Y := fun x => ‖x‖⁻¹ • svProj (ν x) (A x)
    let a := fun x => f x^2 * (‖x‖^2 * d x)
    let b := fun x => f x * P x (A x) ((2:ℝ) • (‖x‖ • gapBaseGradient S f x))
    V ⊆ I → (∀ K ⊆ I, IsCompact K → IntegrableOn d K μ) →
    (∀ ψ : E3 → ℝ, ContDiff ℝ 1 ψ → IsCompact (S ∩ tsupport ψ) → S ∩ tsupport ψ ⊆ I →
      let u := fun x => ψ x * d x
      let g := fun x => ⟪fluxIntrinsicTensor F S x (Y x),gapBaseGradient S ψ x⟫
      IntegrableOn u S μ ∧ IntegrableOn g S μ ∧ (∫ x in S, u x ∂μ) = ∫ x in S, g x ∂μ) →
    IntegrableOn a V ν₀ ∧ IntegrableOn b V ν₀ ∧
      (∫ x in V, a x ∂ν₀) = ∫ x in V, b x ∂ν₀ := by
  intro I ν P Y a b hsub hd ht
  have hI : MeasurableSet I := count_domain_measurable hs hp M δ (i+1)
  have hS : I ⊆ S := fun _ hx => hx.1.1
  obtain ⟨L,hL⟩ := hl
  have hL' := hL.mono hS
  have hk' := radial_last_edge_support hsub hS hk hz
  have hw := band_curl_count_test (Y := Y) hs hp hF hh hd ht
  have hdf := (hw f ⟨L,hL'⟩ hk').2.2.2
  obtain ⟨hkk,hll⟩ := (tube_product_lip (v := f) hk' ⟨L,hL'⟩
    (fun _ _ => ⟨univ,univ_mem,L,hL'.mono inter_subset_left⟩)).1
  obtain ⟨hu,hg,he,_⟩ := hw (f*f) hll hkk
  let w := fun x => 2 * f x * P x (Y x) (gapBaseGradient S f x)
  have heq : (fun x => ⟪fluxIntrinsicTensor F S x (Y x),gapBaseGradient S (f*f) x⟫) =ᵐ[
      (μ).restrict I] w := by
    filter_upwards [hdf,ae_restrict_mem hI] with x h hx
    exact band_curl_test_square hs (hS hx) hx.1.2.1 h (Y x)
  have hzero (x) (hx : x ∈ I \ V) : f x = 0 :=
    (hz x (hS hx.1) hx.2).self_of_nhdsWithin (hS hx.1)
  obtain ⟨hia,ha⟩ := band_moment_measure (f := a) hI hv hsub hu
    (fun x hx => by simp [hzero x hx]) (by
      intro x hx
      have h := (hsub hx).1.2.1
      unfold a
      rw [Pi.mul_apply,rpow_neg (norm_nonneg _),rpow_two]
      field_simp)
  obtain ⟨hib,hb⟩ := band_moment_measure (f := b) hI hv hsub (hg.congr heq)
    (fun x hx => by simp [w,hzero x hx]) (by
      intro x hx
      have h := (hsub hx).1.2.1
      have hP (v : E3) : P x (svProj (ν x) (A x)) v = P x (A x) v := by
        change joP F (x,ν x) (A x - ⟪ν x,A x⟫ • ν x) v = _
        rw [map_sub,map_smul,sub_apply,smul_apply,(joP_radial (hF x (hS (hsub hx)))
          (hh x (hS (hsub hx))) v).1,smul_zero,sub_zero]
      unfold w b Y
      rw [map_smul,smul_apply,smul_eq_mul,hP,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
        rpow_neg (norm_nonneg _),rpow_two]
      field_simp)
  exact ⟨hia,hib,ha.trans (he.trans ((integral_congr_ae heq).trans hb.symm))⟩

theorem radial_last_edge_gamma {F : E3 → E3 → ℝ} {S : Set E3} {N e : E3 → E3}
    {M θ : ℝ} {δ : ℕ → ℝ} {j : ℕ} {W : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hg : ContDiffOn ℝ 1 (radialG F N e) S)
    (hw : ∀ x ∈ countDomain S M δ j, 0 < W x)
    (hreg : bandRegular E3 S (countDomain S M δ j) W) :
    ContinuousOn (radialGamma F S N e W θ) (countCore S M δ j) := by
  let g := radialG F N e
  have hnorm (x) (hx : x ∈ S) : 0 < ‖x‖ := norm_pos_iff.mpr (hp.1 hx).2
  have hgrad : ContinuousOn (gapBaseGradient S g) S := by
    intro x hx
    obtain ⟨p,_,hc',hm,he',_⟩ := band_retract hs hx (hnorm x hx)
    have hG : ContDiffAt ℝ 1 (fun z => g (p z)) x :=
      ((hg _ hm.self_of_nhds).comp x hc'.contDiffWithinAt (mapsTo_preimage p S)).contDiffAt hm
    exact flux_branch_gradient_continuous hs hx hG (he'.mono fun _ h => congrArg g h.symm)
  have hX : ContinuousOn (radialX F S N e) S :=
    ((continuousOn_id.norm.inv₀ (fun x hx => (hnorm x hx).ne')).smul
      (continuousOn_id.sub ((hc.inner (𝕜 := ℝ) continuousOn_id).smul hc))).add
        (continuousOn_id.norm.smul hgrad)
  exact ((band_cube_weight_continuous hs hw hreg θ).2.mono
    (count_core_subset S M δ j)).add ((hX.const_smul θ).mono
      (show countCore S M δ j ⊆ S from fun _ hx => hx.1.1))

private theorem radial_last_edge_young {P : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    {K q t : ℝ} (ht : 0 < t)
    (hp : ∀ v, 0 ≤ P v v ∧ P v v ≤ K*‖v‖^2)
    (hs : ∀ v w, P v w = P w v) {A : E3} (ha : P A A ≤ q) (f : ℝ) (G Γ : E3) :
    |f * P A G - f^2 * P A Γ| ≤ t*(f^2*q) + (K/t)*‖f • Γ - G‖^2 := by
  let D := f • Γ - G
  have hy : |f * P A D| ≤ t*(f^2*q) + (K/t)*‖D‖^2 := by
    have hu := (hp (D + (t*f) • A)).1
    have hl := (hp (D - (t*f) • A)).1
    simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul,hs D A] at hu hl
    have hh := mul_le_mul_of_nonneg_left ha (sq_nonneg (t*f))
    have hb : 0 ≤ P D D + (t*f)^2*P A A :=
      add_nonneg (hp D).1 (mul_nonneg (sq_nonneg _) (hp A).1)
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add,← mul_assoc t (K/t),mul_div_cancel₀ _ ht.ne',
      show t*|f * P A D| = |t * (f * P A D)| by rw [abs_mul t,abs_of_pos ht]]
    exact abs_le.mpr ⟨by linarith only [hu,hb,hh,(hp D).2],by linarith only [hl,hb,hh,(hp D).2]⟩
  rw [show f * P A G - f^2 * P A Γ = -(f * P A D) by
    unfold D
    rw [map_sub,map_smul,smul_eq_mul]
    ring,abs_neg]
  exact hy

private theorem radial_last_edge_cut {S V : Set E3} {f q : E3 → ℝ}
    {A Γ : E3 → E3} {P : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {K t : ℝ}
    (hv : MeasurableSet V) (ht : 0 < t)
    (hf : ContinuousOn f V) (hA : Measurable A) (hΓ : ContinuousOn Γ V)
    (hc : ContinuousOn P V) (hp : ∀ x ∈ V, ∀ v, 0 ≤ P x v v ∧ P x v v ≤ K*‖v‖^2)
    (hs : ∀ x ∈ V, ∀ v w, P x v w = P x w v)
    (ha : ∀ x ∈ V, P x (A x) (A x) ≤ q x) :
    let b := fun x => f x * P x (A x) ((2:ℝ) • (‖x‖ • gapBaseGradient S f x))
    let D := fun x => f x^2 * q x
    let R := fun x => f x^2 * P x (A x) (Γ x)
    let E := radialDefect S f Γ
    let I := fun g : E3 → ℝ => ∫ x in V, g x ∂ν₀
    IntegrableOn b V ν₀ → IntegrableOn D V ν₀ → IntegrableOn E V ν₀ →
    IntegrableOn R V ν₀ ∧ I b ≤ I R + (t * I D + (K/t) * I E) := by
  intro b D R E I hb hd he
  let L := fun x => t * D x + (K/t) * E x
  have hi : IntegrableOn L V ν₀ := (hd.const_mul t).add (he.const_mul (K/t))
  have hm : AEMeasurable R ((ν₀).restrict V) := by
    have hu : Continuous (fun z : (E3 →L[ℝ] E3 →L[ℝ] ℝ) × E3 => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    have hw : Continuous (fun z : (E3 →L[ℝ] ℝ) × E3 => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact ((hf.pow 2).aemeasurable hv).mul (hw.measurable.comp_aemeasurable
      ((hu.measurable.comp_aemeasurable ((hc.aemeasurable hv).prodMk hA.aemeasurable)).prodMk
        (hΓ.aemeasurable hv)))
  have hcut (x) (hx : x ∈ V) : |b x - R x| ≤ L x :=
    radial_last_edge_young ht (hp x hx) (hs x hx) (ha x hx) _ _ _
  have hr : IntegrableOn R V ν₀ := by
    refine (hb.abs.add hi).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hv] with x hx
    change ‖R x‖ ≤ |b x| + L x
    rw [Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith only [(abs_le.mp (hcut x hx)).2,neg_le_abs (b x)],
      by linarith only [(abs_le.mp (hcut x hx)).1,le_abs_self (b x)]⟩)
  refine ⟨hr,(setIntegral_mono_on hb (hr.add hi) hv ?_).trans_eq ?_⟩
  · intro x hx
    exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (hcut x hx))
  unfold I
  simp only [Pi.add_apply]
  rw [integral_add hr hi]
  unfold L
  rw [integral_add (hd.const_mul t) (he.const_mul (K/t)),integral_const_mul,integral_const_mul]

theorem radial_last_edge_fields {S : Set E3} {F : E3 → E3 → ℝ} {M θ J B K : ℝ}
    {δ : ℕ → ℝ} {i : ℕ} {k : ℝ → ℝ} {W : E3 → ℝ} {x : E3}
    (hs : embedded_surface S) (hx : x ∈ countDomain S M δ (i+1))
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x))
    (hh : ∀ z (t : ℝ), F x (t • z) = |t| * F x z)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hk : Continuous k) (hsupp : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (hJ : 0 < J) (hθ : 0 < θ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    {p n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ}
    (hf : bandFrame S M δ i x p n s a) :
    let ν := gapBaseNormal S x x
    let P := joP F (x,ν)
    let L := δ (i+1)*M
    let g := scaledKernel k L J
    let T := bandLength L
    let d := relativeCurvatureRadius S x
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let m := fun y => bandMass W (p x) (n x) (a y x)
    let A := ∫ u, bandA g θ s 0 (fun y => a y x) m T Y u ∂biasMeasure
    let av := fun E : ℝ → ℝ => ∫ u, bandA g θ s 0 (fun y => a y x) m T E u ∂biasMeasure
    let q := av (fun y => P (Y y) (Y y))
    (∀ v, 0 ≤ P v v ∧ P v v ≤ K*‖v‖^2) →
    (∀ y ∈ s, y ≠ 0 → d * ‖Y y‖ ≤ B) →
    P A A ≤ q ∧ q ∈ Icc (0:ℝ) (K*B^2/d^2) ∧ av (fun _ => 1) ∈ Icc (0:ℝ) 1 := by
  intro ν P L g T d Y m A av q hP hy
  have hx₀ : 0 < ‖x‖ := hx.1.2.1
  have hd : 0 < d := div_pos (cappedRadius_pos hs (by positivity) hx.1.1) hx₀
  have hgc := continuous_scaledKernel hk L J
  have hgs := scaledKernel_support hsupp hJ L
  have hgi : Integrable g :=
    hgc.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hgs)
  have hgu : Function.support g ⊆ Iic (L+J) := fun _ h' => (hgs h').2
  have hg1 : ∫ v, g v = 1 := (integral_scaledKernel hJ k L).trans hone
  have hT : 0 < T := Real.exp_pos _
  have hg0 := scaledKernel_nonneg hn hJ L
  obtain ⟨_,hm,hq⟩ := band_moment_z_square_bound hf hw hgc hgi hgu hg1 hθ hT hg0 hB hK hP hd hy
  refine ⟨?_,hq,hm⟩
  have h := (band_moment_field_energy (F := F) (q := 0) hf hx₀ hw hgc hgi hgu hg1
    hθ hT hg0 hx₀ (le_refl 0) (by simp) (le_refl 0) 0 (‖x‖⁻¹ • svProj ν A) hF hh
    (norm_gapBaseNormal hs hx.1.1) (fun v _ => (hP v).1)
    (by rw [smul_inv_smul₀ hx₀.ne'])).2.1
  rw [smul_inv_smul₀ hx₀.ne',band_tangent_pair hF hh,div_self hx₀.ne',one_pow,one_mul] at h
  exact h

private theorem radial_last_edge_point {f a q Q m r C u t H d w : ℝ} {E : Set E3} {x : E3}
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hc : 0 ≤ C) (hm : m ∈ Icc (0:ℝ) 1)
    (hq : -C ≤ Q) (hu : 0 ≤ u)
    (h : |a - q - m * (r*Q) + w - u| ≤ t/d^2 + E.indicator (fun _ => H/d^2) x) :
    f^2*q - (f^2*a + f^2*|w| + t*(f^2*d^(-2:ℝ)) + C*(f^2*r)) ≤
      H * E.indicator (fun _ => f^2*d^(-2:ℝ)) x := by
  have hQ : -(C*r) ≤ m * (r*Q) := by
    have hu' := mul_le_mul_of_nonneg_left hq (mul_nonneg hm.1 hr)
    have hv := mul_le_of_le_one_left (mul_nonneg hc hr) hm.2
    linarith only [hu',hv]
  have h₀ : q - (a + |w| + t/d^2 + C*r) ≤ E.indicator (fun _ => H/d^2) x := by
    linarith only [(abs_le.mp h).1,hQ,hu,le_abs_self w]
  have h₁ := mul_le_mul_of_nonneg_left h₀ (sq_nonneg f)
  rw [rpow_neg hd,rpow_two]
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx] at h₁ ⊢
    simp only [div_eq_mul_inv] at h₁
    linarith only [h₁]
  rw [indicator_of_notMem hx] at h₁ ⊢
  simp only [div_eq_mul_inv] at h₁
  linarith only [h₁]

private theorem radial_last_edge_residual {S V E : Set E3} {d q m w u f : E3 → ℝ}
    {F : E3 → E3 → ℝ} {M C H σ κ B : ℝ} (hv : MeasurableSet V) (hs : V ⊆ S)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hf : ContinuousOn f V)
    (hunit : (∫ x in S, f x^2 ∂ν₀) = 1)
    (hrad : ∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ exp (-M/2))
    (hm : ∀ x ∈ V, m x ∈ Icc (0:ℝ) 1) :
    let ν := fun x => gapBaseNormal S x x
    let h := relativeCurvatureRadius S
    let Q := fun x (e : Fin 2 → E3) => joQ F (x,ν x) e
      (fun j => gapTangentialShape S (gapBaseNormal S x) x (e j))
    let a := fun x => f x^2 * (‖x‖^2 * d x)
    let T := fun x => f x^2 * h x^(-2:ℝ)
    let D := fun x => f x^2 * q x
    let Y := fun x => f x^2 * |w x|
    let I := fun g : E3 → ℝ => ∫ x in V, g x ∂ν₀
    (∀ x ∈ V, ∃ e : Fin 2 → E3, Orthonormal ℝ e ∧ (∀ j, ⟪ν x,e j⟫ = 0) ∧ -C ≤ Q x e) →
    (∀ᵐ x ∂(μ).restrict V, (0 ≤ u x ∧ u x ≤ B / h x^2) ∧
      ∀ e : Fin 2 → E3, Orthonormal ℝ e → (∀ j, ⟪ν x,e j⟫ = 0) →
      |‖x‖^2*d x - q x - m x*(‖x‖^2*Q x e) + w x - u x| ≤
        σ/h x^2 + E.indicator (fun _ => H/h x^2) x) →
    IntegrableOn a V ν₀ → IntegrableOn T V ν₀ → IntegrableOn D V ν₀ → IntegrableOn Y V ν₀ →
    (∫⁻ x in V ∩ E, ENNReal.ofReal (T x) ∂ν₀) ≤ ENNReal.ofReal (κ^2) →
    I D ≤ I a + I Y + σ * I T + C * exp (-M) + H * κ^2 := by
  intro ν h Q a T D Y I hQ hres ha hT hD hY hrare
  let G := fun x => f x^2 * ‖x‖^2
  have hi : IntegrableOn (fun x => f x^2) S ν₀ := by
    by_contra hn
    exact one_ne_zero (hunit.symm.trans (integral_undef hn))
  have hi' := hi.mono_set hs
  have hb (x) (hx : x ∈ V) : G x ≤ exp (-M) * f x^2 := by
    by_cases hz : f x = 0
    · simp [G,hz]
    rw [mul_comm (exp _),show -M = (-M/2)+(-M/2) by ring,exp_add,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hrad x (hs hx) hz) 2)
      (sq_nonneg _)
  have hg : IntegrableOn G V ν₀ := by
    refine (hi'.const_mul (exp (-M))).mono'
      (((hf.pow 2).mul (continuousOn_id.norm.pow 2)).aestronglyMeasurable hv) ?_
    filter_upwards [ae_restrict_mem hv] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ G x from mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hb x hx
  have hG : I G ≤ exp (-M) := by
    refine (setIntegral_mono_on hg (hi'.const_mul (exp (-M))) hv hb).trans ?_
    rw [integral_const_mul]
    exact mul_le_of_le_one_right (exp_pos _).le
      ((setIntegral_mono_set hi (ae_of_all _ fun x => sq_nonneg _) (Eventually.of_forall
        (fun _ hx => hs hx))).trans_eq hunit)
  have hrad' : (ν₀).restrict V ≪ (μ).restrict V := by
    rw [radialMeasure,restrict_withDensity hv]
    exact withDensity_absolutelyContinuous _ _
  let L := fun x => a x + Y x + σ*T x + C*G x
  have hL : IntegrableOn L V ν₀ := ((ha.add hY).add (hT.const_mul σ)).add (hg.const_mul C)
  have hbound : (∫ x in V, D x - L x ∂ν₀) ≤ H * κ^2 := by
    refine band_moment_rare_error hv (hD.sub hL) hH (sq_nonneg κ) hrare ?_
    filter_upwards [hrad'.ae_le hres,ae_restrict_mem hv] with x hx hx'
    obtain ⟨e,he,he',hq⟩ := hQ x hx'
    have hh : 0 ≤ h x := div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
    exact radial_last_edge_point (f := f x) hh (sq_nonneg _) hC (hm x hx') hq hx.1.1
      (hx.2 e he he')
  rw [integral_sub hD hL] at hbound
  unfold L at hbound
  have hi₀ : IntegrableOn (fun x => a x + Y x) V ν₀ := ha.add hY
  have hi₁ : IntegrableOn (fun x => a x + Y x + σ*T x) V ν₀ := hi₀.add (hT.const_mul σ)
  rw [integral_add hi₁ (hg.const_mul C),integral_add hi₀ (hT.const_mul σ),
    integral_add ha hY,integral_const_mul,integral_const_mul] at hbound
  unfold I at hG ⊢
  linarith only [hbound,mul_le_mul_of_nonneg_left hG hC]

/-- §7. Here σ is the sum of the bandwidth error C₁/J
and the pointwise tolerance in the physical edge equation. -/
theorem radial_last_edge {S V E : Set E3} {i : ℕ} {M : ℝ} {δ : ℕ → ℝ}
    {F : E3 → E3 → ℝ} {A Γ : E3 → E3} {f d q m w u : E3 → ℝ}
    {K B B₀ C H σ ζ κ t ξ : ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hF : ∀ x ∈ S, ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x))
    (hh : ∀ x ∈ S, ∀ z (t : ℝ), F x (t • z) = |t| * F x z)
    (hv : MeasurableSet V) (hl : ∃ L, LipschitzOnWith L f S)
    (hk : HasCompactSupport (S.domRestrict f))
    (hz : ∀ x ∈ S, x ∉ V → f =ᶠ[𝓝[S] x] fun _ => 0)
    (hrad : ∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ exp (-M/2))
    (hunit : (∫ x in S, f x^2 ∂ν₀) = 1)
    (hΓ : ContinuousOn Γ V) (hA : Measurable A) (hq : Measurable q)
    (ht : 0 < t) (hK : 0 ≤ K) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    let U := countDomain S M δ (i+1)
    let ν := fun x => gapBaseNormal S x x
    let P := fun x => joP F (x,ν x)
    let Z := fun x => ‖x‖⁻¹ • svProj (ν x) (A x)
    let h := relativeCurvatureRadius S
    let Q := fun x (e : Fin 2 → E3) => joQ F (x,ν x) e
      (fun j => gapTangentialShape S (gapBaseNormal S x) x (e j))
    let T := fun x => f x^2 * h x^(-2:ℝ)
    let D := fun x => f x^2 * q x
    let R := fun x => f x^2 * P x (A x) (Γ x)
    let Y := fun x => f x^2 * |w x|
    let I := fun g : E3 → ℝ => ∫ x in V, g x ∂ν₀
    V ⊆ U → ContinuousOn P V →
    (∀ x ∈ V, ∀ v, 0 ≤ P x v v ∧ P x v v ≤ K*‖v‖^2) →
    (∀ x ∈ V, P x (A x) (A x) ≤ q x ∧ q x ∈ Icc (0:ℝ) (K*B^2/h x^2) ∧ m x ∈ Icc (0:ℝ) 1) →
    (∀ x ∈ V, ∃ e : Fin 2 → E3, Orthonormal ℝ e ∧ (∀ j, ⟪ν x,e j⟫ = 0) ∧ -C ≤ Q x e) →
    (∀ᵐ x ∂(μ).restrict U, (0 ≤ u x ∧ u x ≤ B₀ / h x^2) ∧
      ∀ e : Fin 2 → E3, Orthonormal ℝ e → (∀ j, ⟪ν x,e j⟫ = 0) →
      |‖x‖^2*d x - q x - m x*(‖x‖^2*Q x e) + w x - u x| ≤
        σ/h x^2 + E.indicator (fun _ => H/h x^2) x) →
    (∀ J ⊆ U, IsCompact J → IntegrableOn d J μ) →
    (∀ ψ : E3 → ℝ, ContDiff ℝ 1 ψ → IsCompact (S ∩ tsupport ψ) → S ∩ tsupport ψ ⊆ U →
      let v := fun x => ψ x * d x
      let g := fun x => ⟪fluxIntrinsicTensor F S x (Z x),gapBaseGradient S ψ x⟫
      IntegrableOn v S μ ∧ IntegrableOn g S μ ∧ (∫ x in S, v x ∂μ) = ∫ x in S, g x ∂μ) →
    IntegrableOn (radialDefect S f Γ) S ν₀ → (∫ x in S, radialDefect S f Γ x ∂ν₀) ≤ ξ →
    IntegrableOn T V ν₀ → IntegrableOn Y V ν₀ → I Y ≤ (ζ+κ)*I T + κ →
    (∫⁻ x in V ∩ E, ENNReal.ofReal (T x) ∂ν₀) ≤ ENNReal.ofReal (κ^2) →
    IntegrableOn D V ν₀ ∧ IntegrableOn R V ν₀ ∧
      I D ≤ I R + (t*(K*B^2*I T) + (K/t)*ξ + ((ζ+κ)*I T + κ) +
        σ * I T + C * exp (-M) + H * κ^2) := by
  intro U ν P Z h Q T D R Y I hsub hpc hP hfie hQ hres hd htest hiE hE hiT hiY hY hrare
  have hS : V ⊆ S := fun _ hx => (hsub hx).1.1
  have hf := hl.choose_spec.continuousOn.mono hS
  have hb (x) (hx : x ∈ V) : ‖D x‖ ≤ K*B^2*T x := by
    obtain ⟨hl',hu⟩ := (hfie x hx).2.1
    have hh' : 0 ≤ h x := div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
    unfold D T
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hl'),rpow_neg hh',rpow_two]
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg (f x))).trans_eq (by ring)
  have hiD : IntegrableOn D V ν₀ := by
    refine (hiT.const_mul (K*B^2)).mono'
      (((hf.pow 2).aemeasurable hv).mul hq.aemeasurable).aestronglyMeasurable ?_
    exact (ae_restrict_mem hv).mono hb
  have hD : I D ≤ K*B^2*I T := by
    unfold I
    rw [← integral_const_mul]
    exact setIntegral_mono_on hiD (hiT.const_mul _) hv (fun x hx =>
      (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (hb x hx)))
  have hE' : I (radialDefect S f Γ) ≤ ξ :=
    (setIntegral_mono_set hiE (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall fun _ h => hS h)).trans hE
  obtain ⟨ha,hb',he⟩ := radial_last_edge_test (A := A) hs hp hF hh hv hl hk hz hsub hd htest
  obtain ⟨hiR,hcut⟩ := radial_last_edge_cut hv ht hf hA hΓ hpc hP
    (fun x hx => joP_symmetric (hF x (hS hx))) (fun x hx => (hfie x hx).1)
    hb' hiD (hiE.mono_set hS)
  have hedge := radial_last_edge_residual hv hS hC hH hf hunit hrad
    (fun x hx => (hfie x hx).2.2) hQ (ae_restrict_of_ae_restrict_of_subset hsub hres)
    ha hiT hiD hiY hrare
  let a := fun x => f x^2 * (‖x‖^2 * d x)
  let b := fun x => f x * P x (A x) ((2:ℝ) • (‖x‖ • gapBaseGradient S f x))
  change I a = I b at he
  change I D ≤ I a + I Y + σ*I T + C*exp (-M) + H*κ^2 at hedge
  change I b ≤ I R + (t*I D + (K/t)*I (radialDefect S f Γ)) at hcut
  rw [he] at hedge
  refine ⟨hiD,hiR,?_⟩
  have h₀ := mul_le_mul_of_nonneg_left hD ht.le
  have h₁ := mul_le_mul_of_nonneg_left hE' (div_nonneg hK ht.le)
  linarith only [hedge,hcut,h₀,h₁,hY]

/-- With the bandwidth and the line tolerance already fixed, a single
smaller tolerance suffices for the cube estimate, the pointwise residual
and the squared cutoff defect. The threshold is independent of M. -/
theorem radial_last_edge_budget {K B C H r ζ D a : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hr : 0 < r) (hz : 0 < ζ) (hD : 0 ≤ D)
    (hline : ∀ {κ m : ℝ}, κ ≤ ζ → 0 ≤ m → m ≤ D →
      a*m + ((ζ+κ)*m + κ) ≤ r^2/4) :
    ∃ t ρ : ℝ, 0 < t ∧ 0 < ρ ∧ ∀ᶠ M : ℝ in atTop,
      ∀ {κ ξ ε m : ℝ}, κ ∈ Ioc (0:ℝ) ρ → ξ ≤ ρ → ε ≤ ρ → 0 ≤ m → m ≤ D →
      t*(K*B^2*m) + (K/t)*ξ + ((ζ+κ)*m + κ) + (a+ε)*m + C*exp (-M) + H*κ^2 ≤ r^2/2 := by
  let d := r^2/16
  have hd : 0 < d := by unfold d; positivity
  let t := d/(K*B^2*D+1)
  have ht : 0 < t := by unfold t; positivity
  let ρ := min ζ (min 1 (d/(K/t + D + H + 1)))
  have hρ : 0 < ρ := lt_min hz (lt_min zero_lt_one (by positivity))
  have h₀ : ρ ≤ ζ := min_le_left _ _
  have h₁ : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : ρ * (K/t + D + H + 1) ≤ d := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have h₃ : t * (K*B^2*D+1) = d := div_mul_cancel₀ _ (by positivity)
  have hlim : Tendsto (fun M => C*exp (-M)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_exp_neg_atTop_nhds_zero.const_mul C
  refine ⟨t,ρ,ht,hρ,?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds hd)] with M hM
  intro κ ξ ε m hκ hξ hε hm hm'
  have hu := hline (hκ.2.trans h₀) hm hm'
  have h₄ : t*(K*B^2*m) ≤ d := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) h₃.le
    exact (mul_le_mul_of_nonneg_left hm' (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
  have h₅ := mul_le_mul_of_nonneg_left hξ (div_nonneg hK ht.le)
  have h₆ := mul_le_mul hε hm' hm hρ.le
  have h₇ := mul_le_mul_of_nonneg_left
    ((pow_le_of_le_one hκ.1.le (hκ.2.trans h₁) (by decide : (2:ℕ) ≠ 0)).trans hκ.2) hH
  change C * exp (-M) < d at hM
  unfold d at h₄ hM h₂
  linarith only [hu,h₄,h₅,h₆,h₇,hM,h₂,hρ,sq_nonneg r]

open Bundle Manifold
open scoped Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)

/-- The lower bound for the zeroth order term and the upper bound
for the Hessian are fixed on the original chart. -/
theorem radial_last_edge_coefficients
    {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
    {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ →
    let ν := fun x => gapBaseNormal S x x
    let P := fun x => joP F (x,ν x)
    let Q := fun x (e : Fin 2 → E3) => joQ F (x,ν x) e
      (fun j => gapTangentialShape S (gapBaseNormal S x) x (e j))
    ContinuousOn P S ∧ ∀ x ∈ S, ContDiffAt ℝ 3 (Function.uncurry F) (x,ν x) ∧
      (∀ v, 0 ≤ P x v v ∧ P x v v ≤ K*‖v‖^2) ∧
      (∃ e : Fin 2 → E3, Orthonormal ℝ e ∧ (∀ j, ⟪ν x,e j⟫ = 0) ∧ -C ≤ Q x e) := by
  intro F
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hi := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨l,J,hl,hJ,hb⟩ := chartIntegrand_bounds hc hi hG (isCompact_closedBall _ _) htarget
  obtain ⟨K,hK,hP⟩ := band_switch_tensor he hG htarget
  refine ⟨K,J^2/l+3*J,hK,by positivity,?_⟩
  intro S hs hp ν P Q
  have hp' := (band_cube_continuous (g := fun _ => 1) he hG htarget hs hp
    (fun _ _ _ _ _ _ => ⟨contDiffAt_const,rfl⟩)).2
  refine ⟨hp',?_⟩
  intro x hx
  have hu := ball_subset_closedBall (hp.1 hx).1
  have hn := norm_gapBaseNormal hs hx
  obtain ⟨_,⟨_,h₂,h₃⟩,hell⟩ := hb x hu _ hn
  have hf : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν x) :=
    contDiffAt_chartIntegrand hc hi hG (htarget hu) (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hell' (v : E3) (hv : ⟪ν x,v⟫ = 0) : l*‖v‖^2 ≤ P x v v :=
    (hell v hv).trans_eq (chart_vertical_hessian (hf.of_le (by decide)) v v).symm
  obtain ⟨e,ho,ht⟩ := jo_patch_frame hn
  refine ⟨hf,hP x hu _ hn,e,ho,ht,?_⟩
  exact (band_moment_potential_bound (q := Q x e) hs hx hl hf h₂ h₃ hell' ⟨e,ho,ht,rfl⟩).1

end RemovableSingularityLean.StableRemoval
