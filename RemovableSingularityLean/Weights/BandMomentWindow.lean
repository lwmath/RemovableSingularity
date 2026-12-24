/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentInverse
public import RemovableSingularityLean.Weights.BandMomentRay
import RemovableSingularityLean.Weights.BandRadialProjection
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.IntrinsicFlux.FluxRealWeights
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.IntrinsicFlux.FluxMomentsCover
import RemovableSingularityLean.RemovalCriteria.WhiteData
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed moment estimates for the actual test on one rescaled window

§7. The same intrinsic cells give both inequalities.
The remaining cutoff, radial and coefficient terms are bounded by
their three squared costs and an arbitrarily small multiple of the
moment. The ellipticity constant is fixed before the choice of window.
-/

public section

namespace RemovableSingularityLean.Weights

open Real IntrinsicFlux OneSidedCurvature LocalGeometry RemovalCriteria
open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology ContDiff ENNReal

local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal
local notation "U₀" => ball (0:E3) 1

private theorem band_moment_cutoff_young {κ b η t C m : ℝ} (u : ℝ) (hκ : 0 < κ)
    (hb : |b| ≤ η*C) (ht : |t| ≤ m) :
    b*u*t ≤ κ*η^2*u^2 + 1/(4*κ)*(C*m)^2 := by
  have hh : b*u*t ≤ η*C*|u| * m := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) ht
      (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hb) (abs_nonneg _))
  have h := sq_nonneg (2*κ*η*|u| - C*m)
  rw [sub_sq,mul_pow,sq_abs] at h
  have hk : 0 < 4*κ := by positivity
  apply (mul_le_mul_iff_right₀ hk).mp
  rw [mul_add,← mul_assoc (4*κ) (1/(4*κ)),mul_one_div_cancel hk.ne',one_mul]
  linarith only [h,mul_le_mul_of_nonneg_left hh hk.le]

theorem band_moment_signed_remainder {S : Set E3} {x e : E3} {χ : E3 → ℝ}
    {a b η K κ : ℝ} (w ψ s θ τ D : ℝ) (hs : embedded_surface S) (hx : x ∈ S)
    (hx' : x ≠ 0) (hκ : 0 < κ) (hb : 0 ≤ b) (hb' : b ≤ η) :
    let Q := χ x^2 * w
    let f := χ x * √(w * ψ)
    let g := f * √b
    let r := 2*χ x*w*⟪gapBaseGradient S χ x,e⟫ + θ*Q*⟪‖x‖⁻¹ • bandR S x,e⟫
    let C := r*ψ*b*a/s
    let L := (K * (2*√(w * ψ)*‖gapBaseGradient S χ x‖))^2 +
      (K * (|θ*f| * ‖x‖⁻¹))^2 + (|τ| * |D*f|)^2
    ∀ Ω : Set E3, f ≠ 0 → (x ∈ Ω → ‖e‖ = 1 ∧ 0 ≤ a ∧ a ≤ K) →
    Ω.indicator (fun _ => C) x + |τ| * D*(g^2/s) ≤
      3*κ*η^2*(f/s)^2 + 1/(4*κ)*L := by
  intro Q f g r C L Ω hf h
  have hη := hb.trans hb'
  have hg : |τ| * D*(g^2/s) ≤ κ*η^2*(f/s)^2 + 1/(4*κ)*(|τ| * |D*f|)^2 := by
    have ha : abs (b * |τ|) ≤ η*|τ| := by
      rw [abs_mul,abs_abs,abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
    rw [show |τ| * D*(g^2/s) = b*|τ| * (f/s)*(D*f) by
      unfold g; rw [mul_pow,sq_sqrt hb]; ring]
    exact band_moment_cutoff_young _ hκ ha le_rfl
  suffices hh : Ω.indicator (fun _ => C) x ≤
      2*κ*η^2*(f/s)^2 + 1/(4*κ)*((K * (2*√(w * ψ)*‖gapBaseGradient S χ x‖))^2 +
        (K * (|θ*f| * ‖x‖⁻¹))^2) by
    unfold L
    linarith only [hg,hh]
  by_cases ho : x ∈ Ω
  · rw [indicator_of_mem ho]
    obtain ⟨he,ha,ha'⟩ := h ho
    have hb₀ : |b*a| ≤ η*K := by
      rw [abs_of_nonneg (mul_nonneg hb ha)]
      exact mul_le_mul hb' ha' ha hη
    have hR : ‖bandR S x‖ ≤ 1 := by
      have hn := norm_pos_iff.mpr hx'
      rw [band_radial_projection hs hx hn]
      exact (tube_proj_le (norm_gapBaseNormal hs hx) _).trans_eq (by
        rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne'])
    have h₀ (v : E3) : |⟪v,e⟫| ≤ ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans_eq (by rw [he,mul_one])
    let u := 2*√(w*ψ)*⟪gapBaseGradient S χ x,e⟫
    let v := θ*f*⟪‖x‖⁻¹ • bandR S x,e⟫
    have hu : |u| ≤ 2*√(w*ψ)*‖gapBaseGradient S χ x‖ := by
      unfold u
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*√(w*ψ))]
      exact mul_le_mul_of_nonneg_left (h₀ _) (by positivity)
    have hv : |v| ≤ |θ*f| * ‖x‖⁻¹ := by
      unfold v
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((h₀ _).trans ?_) (abs_nonneg _)
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hR
    have hw : 0 < w*ψ := by
      by_contra! h'
      exact hf (by unfold f;rw [sqrt_eq_zero_of_nonpos h',mul_zero])
    have hdec : r*ψ = f*u + f*v := by
      calc
        _ = 2*χ x*(w*ψ)*⟪gapBaseGradient S χ x,e⟫ +
            θ*χ x^2*(w*ψ)*⟪‖x‖⁻¹ • bandR S x,e⟫ := by unfold r Q;ring
        _ = _ := by
          conv_lhs => rw [← sq_sqrt hw.le]
          unfold f u v
          ring
    rw [show C = b*a*(f/s)*u + b*a*(f/s)*v by unfold C;rw [hdec];ring]
    linarith only [band_moment_cutoff_young (f/s) hκ hb₀ hu,
      band_moment_cutoff_young (f/s) hκ hb₀ hv]
  rw [indicator_of_notMem ho]
  positivity

/-- The first two inequalities are the per-annulus premise in
`band_moment_signs_sum`. The third gives the remainder for that sum.
One may take κ = ξ/48 before choosing the cutoff tolerance. -/
theorem band_moment_window {I : E3 → E3 → ℝ} {l : ℝ} (hl' : 0 < l)
    (hb : ∀ y ∈ U₀, ∀ n : E3, ‖n‖ = 1 → l ≤ I y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), I y (t • z) = |t| * I y z)
    (hi : ∀ y ∈ U₀, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry I) (y,z))
    (hell : ∀ y ∈ U₀, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (I y)) n w w) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    let F := fun y : E3 => I (c + τ • y)
    ∀ {φ : ℝ → ℝ} {η : ℝ}, ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
      (∀ x, 0 ≤ x → φ x = 1) → (∀ x, deriv φ x ≤ 2) → 0 < η → η ≤ 1 →
    ∀ {S V K₀ P : Set E3} {H N d k : ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {T₀ : E3 → ℝ → ℝ},
      embedded_surface S → 0 ≤ N → 0 < d → 0 < k → K₀ ⊆ ball (0:E3) (1/4) →
      (∀ x ∈ S ∩ V, closedBall x d ⊆ K₀) → FluxTurnSelection S V K₀ H d k P A T₀ →
    ∀ (t θ : ℝ) (χ W : E3 → ℝ), LocallyLipschitzOn S χ → LocallyLipschitzOn S W →
    let Ω := fluxOmega S P d k
    let s := fluxRadius S P d k
    let e := fluxDirection S s
    let b := fun x => bandMomentSlope φ η t (s x)
    let Q := fun x => χ x^2 * W x
    let f := fun x => χ x * √(W x * bandPsi φ η t (s x))
    let g := fun x => f x * √(b x)
    let Z := fun x => ‖x‖⁻¹ • bandZ S W θ x
    let r := fun x => 2*χ x*W x*⟪gapBaseGradient S χ x,e x⟫ +
      θ*Q x*⟪‖x‖⁻¹ • bandR S x,e x⟫
    let a := fun x => fluxRadialA F S x (e x)
    let G := fun x => gapBaseGradient S (fun y => log (fluxAdjustedRadius F S P d k y)) x
    let X := fun x => b x • G x
    let R := fun x => b x • fluxIntrinsicTensor F S x (G x)
    let M := fun x => (f x / s x)^2
    let E₁ := fun x => b x^2 * (f x^2 * ‖fluxRadiusDefect F S P d k x‖^2)
    let U := fun x => f x^2 * ⟪R x,X x⟫
    let Y := fun x => f x^2 * ⟪R x,Z x⟫
    let W₂ := fun x => f x^2 * ‖Z x‖^2
    let T := fluxSurfaceTest F S s g
    let C := fun x => if f x = 0 then 0 else
      r x * bandPsi φ η t (s x) * b x * a x / s x
    let W₀ := ∫ x in S, fluxOrdinaryEnergy S f x ∂μ
    let m := ∫ x in S, M x ∂μ
    let X₂ := ∫ x in S, U x ∂μ
    let ZX := ∫ x in S, Y x ∂μ
    let Z₂ := ∫ x in S, W₂ x ∂μ
    let W₁ := ∫ x in S, fluxOrdinaryEnergy S g x ∂μ
    let J₀ := fluxTraceSum (fluxContributing S P V d k) A T₀ (fun x => f x^2 / s x)
    LocallyLipschitzOn S f →
    LocallyLipschitzOn S g →
    (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
    (∀ x ∈ S, f x ≠ 0 → x ≠ 0) →
    IntegrableOn (fluxOrdinaryEnergy S f) S μ →
    (∫⁻ y in S, E (E₁ y) ∂μ) ≤ E (η^2 * (N * W₀)) →
    IntegrableOn T Ω μ → IntegrableOn (fun x => (g x / s x)^2) S μ →
    ∀ B D σ κ : ℝ, 0 < σ → 0 < κ →
    let L := fun x => (K * (2*√(W x * bandPsi φ η t (s x))*‖gapBaseGradient S χ x‖))^2 +
      (K * (|θ*f x| * ‖x‖⁻¹))^2 + (|τ| * |D*f x|)^2
    let R₀ := (∫ x in Ω, C x ∂μ) + |τ| * D * (∫ y in S, g y^2 / s y ∂μ)
    svAreaFactor * ((l/2) * (η/2 * J₀.toReal)) ≤
      (∫ y in Ω, T y ∂μ) + B * W₁ + |τ| * D * (∫ y in S, g y ^ 2 / s y ∂μ) +
      σ * (√W₁ * √(∫ y in S, (g y / s y)^2 ∂μ)) →
    IntegrableOn C Ω μ → IntegrableOn U S μ → IntegrableOn Y S μ →
    IntegrableOn W₂ S μ → IntegrableOn L S μ →
      (3/4 * X₂ + (svAreaFactor*l/4)*η*J₀.toReal ≤ ZX + R₀ +
        η * ((K+2)*N*W₀ + Z₂ + K^2*η^2*m) +
        (B + σ/(2*η))*W₁ + σ/2 * η^2*m ∧
      l/8 * η^2*m ≤ X₂ + η^2 * (2*K*N + l/4*(40/(k*d))^2) * W₀) ∧
      R₀ ≤ 3*κ*η^2*m + 1/(4*κ)*(∫ x in S, L x ∂μ) := by
  obtain ⟨K₁,_,hsize,_⟩ := white_coefficient_bounds hi
  let K := max (1/l) K₁
  have hK : 1/l ≤ K := le_max_left _ _
  have hK' := (one_div_pos.mpr hl').trans_le hK
  refine ⟨K,hK',?_⟩
  intro c τ hτ F φ η hc hmon hl hr hd hη hη' S V K₀ P H N d k A T₀ hs hN hd' hk hK₀
    hm hsel t θ χ W hχ hw Ω s e b Q f g Z r a G X R M E₁ U Y W₂ T C W₀ m X₂ ZX Z₂ W₁ J₀
    hf hg hbuf hx₀ hE herr hT hG B D σ κ hσ hκ L R₀ hflux hC hU hY hW hL
  let p := fun x => b x • Ω.indicator (fun y => (a y / s y) • e y) x
  let J := Ω.indicator (fun x => b x^2 * a x / s x^2)
  have hray := band_moment_rays φ η t θ χ W hs hd' hk hK₀ hsel hχ hw hg hbuf hx₀
  obtain ⟨_,hh',hi',hell'⟩ := flux_scale_inputs hb (fun y _ => hh y) hi hell hτ
  have hpt (x : E3) (hx : x ∈ S) (h : x ∈ Ω → ‖e x‖ = 1 ∧ ⟪gapBaseNormal S x x,e x⟫ = 0)
      (hn : f x ≠ 0) :
      (x ∈ Ω → l ≤ a x ∧ a x ≤ K) ∧
      ∃ v : E3, ⟪p x,v⟫ = J x ∧ ⟪R x,v⟫ = ⟪p x,X x⟫ ∧
        ‖v‖^2 ≤ K*J x ∧ ‖X x-v‖^2 ≤ K*⟪R x-p x,X x-v⟫ := by
    have hxV : x ∈ V := hbuf x hx hn (mem_closedBall_self (by positivity))
    have hxK := hK₀ (hm x ⟨hx,hxV⟩ (mem_closedBall_self hd'.le))
    have hxU : x ∈ U₀ := ball_subset_ball (by norm_num) hxK
    have hx' : x ∈ closedBall (0:E3) (1/2) := mem_closedBall.mpr
      ((mem_ball.mp hxK).le.trans (by norm_num))
    let n := gapBaseNormal S x x
    have hno : ‖n‖ = 1 := norm_gapBaseNormal hs hx
    have hj : ‖joP F (x,n)‖ ≤ K := (hsize (c + τ • x,n) ⟨(flux_scale_patch hτ).2.1 hx',
      mem_closedBall_zero_iff.mpr (hno.le.trans (by norm_num)),hno.ge⟩).1.trans (le_max_right _ _)
    have haux := band_moment_inverse (F := F) (P := P) (d := d) (k := k)
      hs hx hl' hK (b x) (hi' x hxU n (norm_ne_zero_iff.mp (hno.trans_ne one_ne_zero)))
      (hh' x hxU) (hell' x hxU n hno) hj h
    have hp : p x = b x • Ω.indicator (fun _ => (a x / s x) • e x) x := by
      by_cases hΩ : x ∈ Ω <;> simp [p,hΩ]
    have hJ : J x = Ω.indicator (fun _ => b x^2 * a x / s x^2) x := by
      by_cases hΩ : x ∈ Ω <;> simp [J,hΩ]
    rw [hp,hJ]
    exact haux
  constructor
  · apply band_moment_signs hc hmon hl hr hd hη hη' hl' hK' t F S P d k f Q r Z hs hN hd'
      hsel hf hbuf hE herr hT hG B D σ τ hσ hflux hC hU hY hW
    filter_upwards [hray,ae_restrict_mem (measurableSet_gap_surface hs)] with x hy hx
    have ht (hn : f x ≠ 0) := hpt x hx (fun h => ⟨(hy h hn).1,(hy h hn).2.1⟩) hn
    refine ⟨fun hn => (ht hn).2,?_⟩
    intro h hn
    obtain ⟨ha,ha'⟩ := (ht hn).1 h
    exact ⟨(hy h hn).2.2.1,ha,ha',(hy h hn).2.2.2⟩
  have hΩ : MeasurableSet Ω := measurableSet_fluxOmega hs hsel.1
  have hiC : IntegrableOn (Ω.indicator C) S μ :=
    ((integrable_indicator_iff hΩ).mpr hC).integrableOn
  have hM : IntegrableOn M S μ := (flux_real_weights hs hsel hf (fun x hx hn =>
    (closedBall_subset_closedBall (by linarith only [hd'])).trans (hbuf x hx hn))).2.1
  have hG₀ : IntegrableOn (fun x => g x^2 / s x) S μ :=
    (flux_real_weights hs hsel hg (fun x hx hn =>
      (closedBall_subset_closedBall (by linarith only [hd'])).trans
        (hbuf x hx (left_ne_zero_of_mul hn)))).1
  have hu : ∀ᵐ x ∂(surfaceMeasure E3).restrict S, Ω.indicator C x + |τ| * D*(g x^2/s x) ≤
      3*κ*η^2*M x + 1/(4*κ)*L x := by
    filter_upwards [hray,ae_restrict_mem (measurableSet_gap_surface hs)] with x hy hx
    by_cases hn : f x = 0
    · have hC₀ : Ω.indicator C x = 0 := by
        by_cases h : x ∈ Ω
        · simp only [indicator_of_mem h,C,ite_eq_left hn]
        exact indicator_of_notMem h C
      have hL₀ : 0 ≤ L x := by unfold L; positivity
      simpa [hC₀,g,M,hn] using mul_nonneg (by positivity : 0 ≤ 1/(4*κ)) hL₀
    obtain ⟨hb₀,hb₁⟩ := band_moment_slope hc hmon hl hr hη t (s x)
    have hb₂ : 0 ≤ b x := (half_pos hη).le.trans hb₀
    have ha := (hpt x hx (fun h => ⟨(hy h hn).1,(hy h hn).2.1⟩) hn).1
    have hh₀ := band_moment_signed_remainder (χ := χ) (e := e x) (a := a x) (K := K)
      (W x) (bandPsi φ η t (s x)) (s x) θ τ D hs hx (hx₀ x hx hn) hκ hb₂ hb₁ Ω hn
      (fun h => ⟨(hy h hn).1,hl'.le.trans (ha h).1,(ha h).2⟩)
    by_cases h : x ∈ Ω
    · rw [indicator_of_mem h] at hh₀ ⊢
      unfold C
      rw [ite_eq_right hn]
      exact hh₀
    rw [indicator_of_notMem h] at hh₀ ⊢
    exact hh₀
  have hb₀ := integral_mono_ae (hiC.add (hG₀.const_mul (|τ| * D)))
    ((hM.const_mul (3*κ*η^2)).add (hL.const_mul (1/(4*κ)))) hu
  simp only [Pi.add_apply] at hb₀
  rw [integral_add hiC (hG₀.const_mul _),integral_add (hM.const_mul _) (hL.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,setIntegral_indicator hΩ,
    inter_eq_self_of_subset_right (show Ω ⊆ S from fun _ h => h.1)] at hb₀
  exact hb₀

/-- With κ = ξ/48 in the previous theorem, the squared costs have
the tolerance ξ²/192. This gives the remainder premise of
`band_moment_signs_sum` in the same partition. -/
theorem band_moment_cutoff_sum {ξ η Q C₁ : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    (F : Finset ℕ) (M L R : ℕ → ℝ)
    (h : ∀ n ∈ F, R n ≤ 3*(ξ/48)*η^2*M n + 1/(4*(ξ/48))*L n)
    (hc : (∑ n ∈ F, L n) ≤ ξ^2/192*(Q + η^2*(∑ n ∈ F, M n)) + ξ/12*C₁) :
    (∑ n ∈ F, R n) ≤ ξ/8*(Q + η^2*(∑ n ∈ F, M n)) + C₁ := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1/(4*(ξ/48))))).trans ?_
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*(ξ/48))).mp
  rw [mul_add,← mul_assoc (4*(ξ/48)) (1/(4*(ξ/48))),mul_one_div_cancel (by positivity),one_mul]
  linarith only [mul_nonneg (sq_nonneg ξ) hQ]

/-- Sum the estimates of `band_moment_window` at κ = ξ/48 and
`band_moment_energy`. Only the energy of f, the squared Z norm and
the squared cutoff costs need to be controlled separately. -/
theorem band_moment_window_sum {η ξ σ l K N d k B a L C H C₀ C₁ Q : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (hl : 0 < l) (hK : 0 < K) (hN : 0 ≤ N)
    (hB : 0 ≤ B) (ha : a ≤ svAreaFactor*l/4) (ha' : a ≤ l/8) (hQ : 0 ≤ Q)
    (hξ : 0 < ξ) (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀)
    (F : Finset ℕ) (X P T W₀ W₁ Z₂ M R U : ℕ → ℝ)
    (hT : ∀ n ∈ F, 0 ≤ T n) (hM : ∀ n ∈ F, 0 ≤ M n) :
    let m := ∑ n ∈ F, M n
    let E₀ := Q + η^2*m
    let D := 2*K*N + l/4*(40/(k*d))^2
    let A := η*((K+2)*N + 1 + B) + σ/2
    (∀ n ∈ F,
      (3/4 * X n + (svAreaFactor*l/4)*η*T n ≤ P n + R n +
        η * ((K+2)*N*W₀ n + Z₂ n + K^2*η^2*M n) +
        (B + σ/(2*η))*W₁ n + σ/2 * η^2*M n ∧
      l/8 * η^2*M n ≤ X n + η^2 * D * W₀ n) ∧
      R n ≤ 3*(ξ/48)*η^2*M n + 1/(4*(ξ/48))*U n) →
    (∀ n ∈ F, W₁ n ≤ 2*η*W₀ n + 2*η^3*M n) →
    (∑ n ∈ F, W₀ n) ≤ H*E₀ + C₀ →
    (∑ n ∈ F, Z₂ n) ≤ H*E₀ + C₀ →
    (∑ n ∈ F, U n) ≤ ξ^2/192*E₀ + ξ/12*C₁ →
    A*(2*H+2) + (η*K^2 + σ/2) ≤ ξ/8 → A*(2*C₀) + C₁ ≤ C →
    D*(2*H+2) ≤ L → η^2*D*(2*C₀) ≤ C →
      3/4 * (∑ n ∈ F, X n) + a*η*(∑ n ∈ F, T n) ≤
        (∑ n ∈ F, P n) + ξ/4*(Q + η^2*m) + C ∧
      a*η^2*m ≤ (∑ n ∈ F, X n) + L*η^2*(Q + η^2*m) + C := by
  intro m E₀ D A hwin hen hf hZ hu hsmall hC hL hC'
  have hm : 0 ≤ m := Finset.sum_nonneg hM
  have he : 0 ≤ E₀ := by unfold E₀; positivity
  have hscale : H*E₀ + C₀ ≤ (2*H+2)*E₀ + 2*C₀ := by
    linarith only [mul_nonneg hH he,he,hC₀]
  exact band_moment_signs_sum (ξ := ξ) (H := 2*H+2) (C₀ := 2*C₀) (d := d) (k := k)
    hη hσ hl hK hN hB ha ha' hQ F X P T W₀ W₁ Z₂ M R hT hM
    (fun n hn => (hwin n hn).1) (hf.trans hscale) (hZ.trans hscale)
    (band_moment_energy_sum hη hQ F M W₀ W₁ hen hf)
    (band_moment_cutoff_sum hξ hQ F M U R (fun n hn => (hwin n hn).2) hu) hsmall hC hL hC'

end RemovableSingularityLean.Weights
