/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialFlux
public import RemovableSingularityLean.StableRemoval.RadialTransfer
public import RemovableSingularityLean.StableRemoval.RadialProjection
public import RemovableSingularityLean.StableRemoval.RadialConflict
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison of the two tests of the corrected radial field

§7. This reduction assumes the pointwise expansion, the
two differential identities on the surface and the estimates on their
densities. It uses the higher moment, energy and cutoff bounds to
derive the norm lower bound and both integrated tests.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)

private theorem radial_pair_error {P T H V I J K W M A D σ θ w : ℝ}
    (hP : |P - T| ≤ D) (hdiv : T + 2 * H + V = 0)
    (hV : |V-I| ≤ K*M + (1+|A|)*w*θ)
    (hJ : |J-I| ≤ σ * (2+|A|) * θ) (hS : -J ≤ W*M) :
    P + 2*H ≤ (2+|A|)*σ*θ + (D + (K+W)*M + (1+|A|)*w*θ) := by
  linarith only [(abs_le.mp hP).2,hdiv,(abs_le.mp hV).1,(abs_le.mp hJ).2,hS]

/-- At fixed tolerance the angular primitive is chosen before the
sequence index. The vector field and both scalar densities use the
same measurable polar frame. -/
theorem radial_physical_conflict {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {θ : ℕ → ℝ} {f : ℕ → E3 → ℝ}
    {S : Set E3} {N e : E3 → E3} {A C η : ℝ}
    (hs : embedded_surface S) (hp : proper_in S (U \ {0})) (hstat : stationary F S (U \ {0}))
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hme : AEStronglyMeasurable e ((μ).restrict S))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    (hη : 0 < η) (hθ : Tendsto θ atTop (𝓝 0))
    (hfamily : ∀ᶠ i in atTop, 0 < θ i ∧
      (∃ J, LipschitzOnWith J (f i) S) ∧ HasCompactSupport (S.domRestrict (f i)) ∧
      (∀ y ∈ closure {x ∈ S | f i x ≠ 0}, y ∈ S ∧ ‖y‖ < min (1/8) (L/L⁻¹)) ∧
      (∫ x in S, f i x^2 ∂μ) = 1 ∧
      (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S (f i) x‖^2 +
        f i x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * (θ i)^2)
    (hmoment : ∀ᶠ i in atTop,
      (∫ x in S, f i x^2 * relativeCurvatureRadius S x ^ (-(2+η)) ∂μ) ≤ C)
    {R d : ℕ → ℝ} {Γ : ℕ → E3 → E3} {D₀ α : ℝ}
    (hD₀ : 1 ≤ D₀) (hα : 0 ≤ α) (hα' : α < 1)
    (hr : R =o[atTop] θ) (hd : d =o[atTop] θ)
    (hR : ∀ᶠ i in atTop, ∀ x ∈ S, f i x ≠ 0 → ‖x‖ ≤ R i)
    (hX₀ : ∀ x ∈ S, ‖x‖ < 1/8 →
      ‖radialX F S N e x - radialLeading F N e x‖ ≤
        D₀ * ((⟪x,N x⟫/‖x‖)^2 + ‖x‖*gapBaseCurvature S x + ‖x‖))
    (hfield : ∀ᶠ i in atTop,
      let Y := radialWeighted F N (fun y => fluxOrientedFrame (N y) (e y)) (f i)
      (∀ x ∈ S, ⟪N x,Γ i x⟫ = 0) ∧
      IntegrableOn (radialDefect S (f i) (Γ i)) S μ ∧
      (∫ x in S, radialDefect S (f i) (Γ i) x ∂μ) ≤ θ i^4 ∧
      ∃ (hY : MemLp (Y (Γ i)) 2 ((μ).restrict S))
        (hZ : MemLp (Y (radialX F S N e)) 2 ((μ).restrict S)),
        ‖hY.toLp _ - θ i • hZ.toLp _‖ ≤ α * ‖hY.toLp _‖ + d i)
    {K : ℝ} {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0))
    (hdiv : ∀ᶠ i in atTop,
      let a := radialA F N e
      let T := radialTest S N a (f i)
      let H := fun x => f i x^2 * a x * (⟪x,N x⟫/‖x‖)^2
      let V := radialDrift S N e a (f i)
      0 ≤ w i ∧ IntegrableOn T S μ ∧ IntegrableOn H S μ ∧ IntegrableOn V S μ ∧
      (∫ x in S, T x ∂μ) + 2 * (∫ x in S, H x ∂μ) + (∫ x in S, V x ∂μ) = 0 ∧
      ∀ᵐ x ∂(μ).restrict S, |V x - radialFrozen F S N e (f i) x| ≤
        K * radialCost S N (f i) x + w i * (f i x^2 * (‖x‖ * gapBaseCurvature S x)))
    (hstokes : ∀ B : Data → Cov, ContDiff ℝ ∞ B → (∀ p ∈ fluxFrames, B p p.1.2 = 0) →
      ∃ W : ℝ, ∀ᶠ i in atTop,
        let Z := radialStokes S N e (f i) B
        IntegrableOn Z S μ ∧ (∫ x in S, Z x ∂μ) = 0 ∧
        ∀ᵐ x ∂(μ).restrict S,
          |radialAngular S N e (f i) (fluxAngularD B) x + Z x| ≤ W * radialCost S N (f i) x) :
    False := by
  have hX (x) (hx : x ∈ S) (hr : ‖x‖ < 1/8) :=
    radial_projected_point hL hL' hf hell (hp.1 hx) (hn x hx).1
      (he x hx).1 (he x hx).2 (hγ x hx) (hX₀ x hx hr)
  let D := L⁻¹ * D₀
  have hD : L⁻¹ ≤ D := le_mul_of_one_le_right (inv_nonneg.mpr hL.le) hD₀
  have hD' : 0 ≤ D := (inv_nonneg.mpr hL.le).trans hD
  have hsize : ∀ᶠ i in atTop, θ i ≤ 1 ∧ ∀ x ∈ S, f i x ≠ 0 → ‖x‖ ≤ θ i := by
    filter_upwards [hfamily,hR,hr.def zero_lt_one,hθ.eventually (gt_mem_nhds zero_lt_one)]
      with i hi hiR hb ht
    rw [one_mul,Real.norm_of_nonneg hi.1.le,Real.norm_eq_abs] at hb
    exact ⟨ht.le,fun x hx hz => (hiR x hx hz).trans ((le_abs_self _).trans hb)⟩
  have hfg (x) (hx : x ∈ S) :=
    hf x (hp.1 hx).1 _ (norm_ne_zero_iff.mp ((hn x hx).1.trans_ne one_ne_zero))
  have ho (x) (hx : x ∈ S) := flux_oriented_frame (hn x hx).1 (he x hx).1 (he x hx).2
  have hpos : 0 < Real.sqrt (L/4) := by positivity
  refine radial_pairing_conflict (F := F) (n := N) (a := radialA F N e)
    (e := fun y => fluxOrientedFrame (N y) (e y)) (Γ := Γ) (f := f)
    (X := fun _ => radialX F S N e) (C := 2+|A|) (measurableSet_gap_surface hs) hL
    hfg (fun _ hx => (hell _ (hp.1 hx).1 _ (hn _ hx).1).2.2)
    (fun _ hx => (hn _ hx).1) (fun _ hx => (ho _ hx).1) (fun _ hx => (ho _ hx).2)
    (fun x hx => hL.le.trans (radial_A_bounds hL hf hell (hp.1 hx).1
      (hn x hx).1 (he x hx).1 (he x hx).2).1) hα hα' hpos hd ?_ ?_
  · have hlim : Tendsto (fun i => L * ((D+1)*((1+A)*θ i) + D^2*(A*θ i^2) + D*θ i))
        atTop (𝓝 0) := by
      simpa only [mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0)] using
        ((((hθ.const_mul (1+A)).const_mul (D+1)).add
          (((hθ.pow 2).const_mul A).const_mul (D^2))).add (hθ.const_mul D)).const_mul L
    filter_upwards [hfamily,hfield,hsize,hlim.eventually (gt_mem_nhds (by positivity : 0 < L/4))]
      with i hi hi' hsize' ht
    obtain ⟨hθ',hl,hk,hsmall,hm,hE⟩ := hi
    obtain ⟨hΓ,_,_,hY,hZ,hcon⟩ := hi'
    refine ⟨hθ',hΓ,fun x hx => radial_X_tangent F e hs hc hn hx,hY,hZ,?_,hcon⟩
    have hu := radial_X_lower hL hf hell hD' hs hp hc hn he hl hk hθ' hsize'.1 hsize'.2
      hm hE (fun x hx hz => by
        unfold D
        rw [mul_assoc]
        exact (hX x hx (lt_min_iff.mp (hsmall x (subset_closure ⟨hx,hz⟩)).2).1).1) hZ
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,by linarith only [hu,ht]⟩
  obtain ⟨hiC,hC⟩ := radial_cost_small (A := A) (f := f) hs hp hc hn hθ hr (by
    filter_upwards [hfamily,hR] with i hi hiR
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hiR,hi.2.2.2.2⟩)
  have happ := radial_frozen_approx hL hL' hh hf hell hs hp hstat hc hn hme he hγ hη hθ
    hfamily hmoment
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  obtain ⟨B,hB,hb,happ'⟩ := happ σ hσ
  obtain ⟨W,hW⟩ := hstokes B hB hb
  have hq : (fun i => Real.sqrt (θ i)) =o[atTop] (fun _ => (1:ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (by simpa only [Real.sqrt_zero] using hθ.sqrt)
  have h₁ : (fun i => D * (10+26*|A|) * Real.sqrt (θ i) * θ i) =o[atTop] θ := by
    simpa only [one_mul] using
      (hq.const_mul_left (D*(10+26*|A|))).mul_isBigO (isBigO_refl θ atTop)
  have h₂ : (fun i => (1+|A|)*w i*θ i) =o[atTop] θ := by
    simpa only [one_mul] using
      (((isLittleO_one_iff ℝ).mpr hw).const_mul_left (1+|A|)).mul_isBigO (isBigO_refl θ atTop)
  refine ⟨_,(h₁.add (hC.const_mul_left (K+W))).add h₂,?_⟩
  filter_upwards [hfamily,hfield,hsize,hdiv,happ',hW,hiC] with i hi hi' hsize' hdiv' ha hZ' hci
  obtain ⟨ht,hl,hk,hsmall,hm,hE⟩ := hi
  obtain ⟨hΓ,hδ,hδ',hY,hZ,_⟩ := hi'
  obtain ⟨hw,hiT,hiH,hiV,hV,hV'⟩ := hdiv'
  obtain ⟨hiI,hiJ,hJ⟩ := ha
  obtain ⟨hiS,hS,hS'⟩ := hZ'
  have hP := radial_transfer hL hf hell hD hs hp hc hn he hl hk ht hsize'.1 hsize'.2 hm hE
    hδ hδ' hiT hΓ hY hZ (by
      intro x hx hz
      unfold D
      rw [mul_right_comm (L⁻¹ * D₀),mul_assoc L⁻¹]
      exact (hX x hx (lt_min_iff.mp (hsmall x (subset_closure ⟨hx,hz⟩)).2).1).2 _ (hΓ _ hx))
  have herr := radial_flux_error hs hp hc hn hl hk ht hsize'.1 hw hm hE
    (Integrable.sub hiV hiI) hci hV'
  rw [integral_sub' hiV hiI] at herr
  have hst := integral_mono_ae (Integrable.add hiJ hiS).neg (hci.const_mul W) (by
    filter_upwards [hS'] with x hx using (neg_le_abs _).trans hx)
  rw [integral_neg',integral_add' hiJ hiS,hS,add_zero,integral_const_mul] at hst
  exact ⟨hiH,radial_pair_error hP hV herr hJ hst⟩

end RemovableSingularityLean.StableRemoval
