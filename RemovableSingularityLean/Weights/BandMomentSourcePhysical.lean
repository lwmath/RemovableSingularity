/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentPair
public import RemovableSingularityLean.Weights.BandMomentSource
public import RemovableSingularityLean.Weights.BandMomentPairTest
public import RemovableSingularityLean.Weights.BandMomentPotentialScale
public import RemovableSingularityLean.Weights.BandMomentResidualPhysical
public import RemovableSingularityLean.Weights.BandMomentAnnulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The divergence and curl cost of a physical count

§7. Use the actual dilation on the open counting
region. The exchange bound uses the same relative curvature
radius as the potential estimate. The two coarse constants for
integrability do not occur in the estimate.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

private theorem band_moment_exchange_scale {R p d B s K U : ℝ} (hR : 0 < R)
    (hp : 0 < p) (hd : 0 < d) (hs : 0 ≤ s)
    (hb : s ≤ B*(p/R)*d) (hu : 0 ≤ U) (hu' : U ≤ K/d^2) :
    s^2*((R/p)^2*U) ≤ B^2*K := by
  calc
    _ ≤ (B*(p/R)*d)^2*((R/p)^2*U) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hb 2) (by positivity)
    _ ≤ (B*(p/R)*d)^2*((R/p)^2*(K/d^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by field_simp

theorem band_moment_source_physical {S I V₀ : Set E3} {R B K C δ J L₁ L₂ M : ℝ}
    {d E square mass q u f s : E3 → ℝ} {Y : E3 → E3} {F : E3 → E3 → ℝ}
    (hs : embedded_surface S) (hR : R ∈ Ioc (0:ℝ) 1) (hδ : δ ∈ Ioc (0:ℝ) (1/4096))
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hV₀ : V₀ ⊆ I) (hI : I ⊆ S) (hx : ∀ x ∈ I, 0 < ‖x‖ ∧ 0 < relativeCurvatureRadius S x)
    (hE : Measurable E) (ha : Measurable square) (hm : Measurable mass) (hu : Measurable u)
    (hq : ContinuousOn q S) :
    let O := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let V := {y : E3 | 6/256 < ‖y‖ ∧ ‖y‖ < 40/256}
    let X := fun y : E3 => R • y
    let T := {y : E3 | R • y ∈ S} ∩ O
    let D := T ∩ X ⁻¹' I
    let Z := closure {y ∈ T | f y ≠ 0}
    let G := fun y : E3 => F ((0:E3) + R • y)
    let P := fun y => joP G (y,gapBaseNormal T y y)
    let h := relativeCurvatureRadius S
    let a := fun y => (R/‖X y‖)^2*square (X y)
    let Q := fun y => mass (X y)*(R^2*q (X y))
    let U := fun y => (R/‖X y‖)^2*u (X y)
    let b := fun y => R^2*d (X y)
    let w := fun y => R^2*E (X y)
    let r := fun y => b y - a y - Q y - U y
    let H := fun y => f y^2*(C+|r y|)
    let W := fluxOrdinaryEnergy T f
    let L := fun y => f y^2*(|r y|+s y^2*|r y|^2)
    let L' := fun y => f y^2*(|w y|+s y^2*|w y|^2)
    let A := fun y => f y^2*a y
    let E₁ := fun y => f y^2*(s y^2*(b y^2+w y^2))
    embedded_surface T → proper_in T O → MeasurableSet D →
    LocallyLipschitzOn T f → (∀ y ∈ T, f y ≠ 0 → closedBall y (30*δ) ⊆ V) →
    Z ⊆ T ∩ X ⁻¹' V₀ → ContinuousOn s Z →
    (∀ y ∈ T, f y ≠ 0 → 0 < s y ∧ s y ≤ B*(‖X y‖/R)*h (X y)) →
    (∀ x ∈ I, 0 ≤ u x ∧ u x ≤ K/(h x)^2) →
    (∀ x ∈ S, -C ≤ q x ∧ q x ≤ C*(1+gapBaseCurvature S x^2)) →
    (∀ y ∈ D, (∀ v, 0 ≤ P y v v ∧ P y v v ≤ J*‖v‖^2) ∧
      (∀ v, P y v (Y y) = P y (Y y) v) ∧
      P y (Y y) (Y y) ≤ a y ∧ 0 ≤ a y ∧ mass (X y) ∈ Icc (0:ℝ) 1 ∧
      (f y ≠ 0 → s y^2*a y ≤ M)) →
    IntegrableOn d (X '' Z) μ →
    (∀ᵐ x ∂(μ).restrict V₀, |‖x‖^2*d x-square x-mass x*(‖x‖^2*q x)-u x| ≤ L₁/(h x)^2 ∧
      |‖x‖^2*E x| ≤ L₂/(h x)^2) →
    (∀ ψ : E3 → ℝ, (∃ L, LipschitzOnWith L ψ D) → HasCompactSupport (D.domRestrict ψ) →
      let v := fun y => ψ y * b y
      let g := fun y => ⟪fluxIntrinsicTensor G T y (Y y),gapBaseGradient T ψ y⟫
      IntegrableOn v D μ ∧ IntegrableOn g D μ ∧ (∫ y in D, v y ∂μ) = (∫ y in D, g y ∂μ) ∧
        ∀ᵐ y ∂(μ).restrict D, DifferentiableWithinAt ℝ ψ T y) →
    IntegrableOn (fun y => (f y/s y)^2) T μ → IntegrableOn W T μ →
    IntegrableOn A T μ ∧ IntegrableOn L T μ ∧ IntegrableOn L' T μ ∧ AEMeasurable H ((μ).restrict T) ∧
    (∀ y ∈ T, f y ≠ 0 → -C ≤ Q y ∧ 0 ≤ U y) ∧
    IntegrableOn H T μ ∧ (∫ y in T, H y ∂μ) ≤ C * (∫ y in T, W y ∂μ) + ∫ y in T, L y ∂μ ∧
    IntegrableOn (fun y => f y^2) T μ ∧
    (∫ y in T, H y ∂μ) ≤ C * (∫ y in T, f y^2 ∂μ) + ∫ y in T, L y ∂μ ∧
      IntegrableOn (fun y => f y^2*U y) T μ ∧ IntegrableOn E₁ T μ ∧
      (∫ y in T, E₁ y ∂μ) ≤ 4*(M*(∫ y in T, A y ∂μ) + (2*B^2*C)*C*(∫ y in T, W y ∂μ) +
        B^2*K*(J*(∫ y in T, W y ∂μ) + ∫ y in T, H y ∂μ) + ∫ y in T, L y ∂μ) +
        ∫ y in T, L' y ∂μ := by
  intro O V X T D Z G P h a Q U b w r H W L L' A E₁
    ht hp hD hf hmargin hcore hc hb hU hq' hP hd hres htest hi hiW
  have hsub : Z ⊆ D := fun _ h => ⟨(hcore h).1,hV₀ (hcore h).2⟩
  obtain ⟨_,hk,hko,_,_,hm',_⟩ := band_moment_annulus_margins hδ.2
  have hm₀ (y) (hy : y ∈ T ∩ V) := hm' y hy.2
  have hm₁ (y) (hy : y ∈ T) (hz : f y ≠ 0) : closedBall y (13/4*δ) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hδ.1] : 13/4*δ ≤ 30*δ)).trans
      (hmargin y hy hz)
  have hko' := hko.trans inter_subset_left
  obtain ⟨hl,hh⟩ := band_moment_pair_test hp hk hko' hδ.1 hm₀ hf hm₁ inter_subset_left hsub
  have hZ : IsCompact Z :=
    flux_support_compact (flux_support hp hk hko' hδ.1 hm₀ hf hm₁).2.1
  have hz (y) (hy : y ∈ T) (h' : f y ≠ 0) : y ∈ Z := subset_closure ⟨hy,h'⟩
  have hzt : Z ⊆ T := hsub.trans inter_subset_left
  have hX : Measurable X := (continuous_id.const_smul R).measurable
  have hiA : IntegrableOn A T μ := by
    have hma : Measurable a := ((measurable_const.div hX.norm).pow_const _).mul (ha.comp hX)
    have hmA : AEMeasurable A ((μ).restrict T) :=
      ((hf.continuousOn.aemeasurable (measurableSet_gap_surface ht)).pow_const (2:ℕ)).mul
        hma.aemeasurable
    refine (hi.const_mul M).mono' hmA.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface ht)] with y hy
    by_cases hn : f y = 0
    · simp [A,hn]
    have hs₀ := (hb y hy hn).1
    have he := hP y (hsub (hz y hy hn))
    rw [Real.norm_of_nonneg (show 0 ≤ A y from mul_nonneg (sq_nonneg _) he.2.2.2.1)]
    calc
      A y = (s y^2 * a y) * (f y/s y)^2 := by unfold A; field_simp
      _ ≤ M * (f y/s y)^2 := mul_le_mul_of_nonneg_right (he.2.2.2.2.2 hn) (sq_nonneg _)
  obtain ⟨hiL,hiL',hib,hmH⟩ := band_moment_residual_physical hR.1 (measurableSet_gap_surface ht)
    hZ hzt (hV₀.trans hI) (fun x hx' => hx x (hV₀ hx')) hf.continuousOn hc hz hE ha hm hu hq
    (fun _ hy => (hcore hy).2) hd hres
    (fun y hy => hb y (hzt hy)) hi
  have hQ (y) (hy : y ∈ T) (hz' : f y ≠ 0) :
      -C ≤ Q y ∧ s y^2*Q y^2 ≤ (2*B^2*C)*C*(1+gapBaseCurvature T y^2) := by
    obtain ⟨hpos,hb'⟩ := hb y hy hz'
    obtain ⟨hl₀,hu₀⟩ := hq' _ hy.1
    have hh' := band_moment_potential_scale hs hR hC hpos.le hB hy hb' _ _ hl₀ hu₀
      (hP y (hsub (hz y hy hz'))).2.2.2.2.1
    exact ⟨hh'.2.1,hh'.2.2.2⟩
  have hu₀ (y) (hy : y ∈ D) : 0 ≤ U y := mul_nonneg (sq_nonneg _) (hU _ hy.2).1
  have hW (y : E3) : f y^2 ≤ W y := by
    unfold W fluxOrdinaryEnergy
    exact (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  have hiF : IntegrableOn (fun y => f y^2) T μ := by
    refine hiW.mono' ((hf.continuousOn.pow 2).aestronglyMeasurable
      (measurableSet_gap_surface ht)) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hW y
  have hsharp (y : E3) : H y ≤ C * f y^2 + L y := by
    unfold H L
    linarith only [mul_nonneg (sq_nonneg (f y)) (mul_nonneg (sq_nonneg (s y)) (sq_nonneg |r y|))]
  have hmajor (y : E3) : H y ≤ C * W y + L y :=
    (hsharp y).trans (add_le_add (mul_le_mul_of_nonneg_left (hW y) hC) le_rfl)
  have hiH : IntegrableOn H T μ := by
    refine ((hiW.const_mul C).add hiL).mono' (hmH C).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (show 0 ≤ H y by unfold H; positivity)]
    exact hmajor y
  have hcost := integral_mono hiH ((hiW.const_mul C).add hiL) hmajor
  change (∫ y in T, H y ∂μ) ≤ ∫ y in T, C * W y + L y ∂μ at hcost
  rw [integral_add (hiW.const_mul C) hiL,integral_const_mul] at hcost
  have hcost' := integral_mono hiH ((hiF.const_mul C).add hiL) hsharp
  change (∫ y in T, H y ∂μ) ≤ ∫ y in T, C * f y^2 + L y ∂μ at hcost'
  rw [integral_add (hiF.const_mul C) hiL,integral_const_mul] at hcost'
  refine ⟨hiA,hiL,hiL',hmH C,fun y hy hy' => ⟨(hQ y hy hy').1,hu₀ _ (hsub (hz y hy hy'))⟩,
    hiH,hcost,hiF,hcost',?_⟩
  have hu' : Measurable U := ((measurable_const.div hX.norm).pow_const _).mul (hu.comp hX)
  obtain ⟨hiU,hpair⟩ := band_moment_pair (A := a) (q := Q) ht hD inter_subset_left
    (fun y hy hy' => hsub (hz y hy hy')) (fun y hy => lt_trans (by norm_num) hy.1.2.1)
    hJ hC hl hh htest hu' hu₀ (fun y hy => ⟨(hP y hy).1,(hP y hy).2.1,
      fun h' => ⟨(hP y hy).2.2.1,(hQ y hy.1 h').1⟩⟩) hiW hiH
  have hw : Measurable w := measurable_const.mul (hE.comp hX)
  refine ⟨hiU,band_moment_source (q := Q) (J := M) ht hZ.measurableSet hzt hz
    hf.continuousOn hc hib.aestronglyMeasurable.aemeasurable hw (by positivity : 0 ≤ (2*B^2*C)*C)
    (by positivity : 0 ≤ B^2*K) ?_ hiA hiW hiU hiL hiL' _ hpair⟩
  intro y hy hy'
  have hyD := hsub (hz y hy hy')
  obtain ⟨h₁,h₂⟩ := hx _ hyD.2
  obtain ⟨h₃,h₄⟩ := hb y hy hy'
  exact ⟨(hP y hyD).2.2.2.1,(hP y hyD).2.2.2.2.2 hy',(hQ y hy hy').2,hu₀ y hyD,
    band_moment_exchange_scale hR.1 h₁ h₂ h₃.le h₄ (hU _ hyD.2).1 (hU _ hyD.2).2⟩

end RemovableSingularityLean.Weights
