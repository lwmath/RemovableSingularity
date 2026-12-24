/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentPairing
public import RemovableSingularityLean.Weights.BandMomentInterface
import RemovableSingularityLean.IntrinsicFlux.FluxRealWeights
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed pairing and lower bound in the surface measure

§7. Use the same selected cells and the weighted defect
bound for both inequalities. Integrate the positive part of each
difference so that the radius error remains a nonnegative integral.
The missing part of the moment on the closed cores is controlled by
the core estimate of the selection.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry Set Metric
open scoped Topology RealInnerProductSpace ContDiff ENNReal

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

private theorem band_moment_defect_integral {S : Set E3} {u w : E3 → ℝ} {a D : ℝ}
    (hi : IntegrableOn u S μ) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hw : (∫⁻ x in S, E (w x) ∂μ) ≤ E D)
    (h : ∀ᵐ x ∂(surfaceMeasure E3).restrict S, u x ≤ a * w x) :
    (∫ x in S, u x ∂μ) ≤ a * D := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hD)).mp
  have hn : 0 ≤ᵐ[(surfaceMeasure E3).restrict S] (fun x => max (u x) 0) :=
    ae_of_all _ fun _ => le_max_right _ _
  refine (ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part (fun _ => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi.pos_part hn,ENNReal.ofReal_mul ha]
  refine le_trans ?_ (mul_le_mul_right hw (E a))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with x hx
  rw [← ENNReal.ofReal_mul ha,ENNReal.ofReal_max,ENNReal.ofReal_zero]
  exact max_le (ENNReal.ofReal_le_ofReal hx) bot_le

theorem band_moment_signs {φ : ℝ → ℝ} {η l K : ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hd : ∀ x, deriv φ x ≤ 2) (hη : 0 < η) (hη' : η ≤ 1)
    (hl' : 0 < l) (hK : 0 < K) (t : ℝ) (F : E3 → E3 → ℝ) (S P : Set E3)
    (d k : ℝ) (f Q r : E3 → ℝ) (Z : E3 → E3)
    {V K₀ : Set E3} {H N : ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {T₀ : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (hN : 0 ≤ N) (hd' : 0 < d)
    (hsel : FluxTurnSelection S V K₀ H d k P A T₀)
    (hf : LocallyLipschitzOn S f)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    let Ω := fluxOmega S P d k
    let s := fluxRadius S P d k
    let e := fluxDirection S s
    let a := fun x => fluxRadialA F S x (e x)
    let b := fun x => bandMomentSlope φ η t (s x)
    let g := fun x => f x * √(b x)
    let G := fun x => gapBaseGradient S (fun y => log (fluxAdjustedRadius F S P d k y)) x
    let X := fun x => b x • G x
    let R := fun x => b x • fluxIntrinsicTensor F S x (G x)
    let p := fun x => b x • Ω.indicator (fun y => (a y / s y) • e y) x
    let J := Ω.indicator (fun x => b x^2 * a x / s x^2)
    let M := fun x => (f x / s x)^2
    let E₁ := fun x => b x^2 * (f x^2 * ‖fluxRadiusDefect F S P d k x‖^2)
    let U := fun x => f x^2 * ⟪R x,X x⟫
    let Y := fun x => f x^2 * ⟪R x,Z x⟫
    let W := fun x => f x^2 * ‖Z x‖^2
    let T := fluxSurfaceTest F S s g
    let C := fun x => if f x = 0 then 0 else
      r x * bandPsi φ η t (s x) * b x * a x / s x
    let W₀ := ∫ x in S, fluxOrdinaryEnergy S f x ∂μ
    let m := ∫ x in S, M x ∂μ
    let X₂ := ∫ x in S, U x ∂μ
    let ZX := ∫ x in S, Y x ∂μ
    let Z₂ := ∫ x in S, W x ∂μ
    let W₁ := ∫ x in S, fluxOrdinaryEnergy S g x ∂μ
    let J₀ := fluxTraceSum (fluxContributing S P V d k) A T₀ (fun x => f x^2 / s x)
    IntegrableOn (fluxOrdinaryEnergy S f) S μ →
    (∫⁻ y in S, E (E₁ y) ∂μ) ≤ E (η^2 * (N * W₀)) →
    IntegrableOn T Ω μ → IntegrableOn (fun x => (g x / s x)^2) S μ →
    ∀ B D σ τ : ℝ, 0 < σ →
    svAreaFactor * ((l/2) * (η/2 * J₀.toReal)) ≤
      (∫ y in Ω, T y ∂μ) + B * W₁ + |τ| * D * (∫ y in S, g y ^ 2 / s y ∂μ) +
      σ * (√W₁ * √(∫ y in S, (g y / s y)^2 ∂μ)) →
    IntegrableOn C Ω μ → IntegrableOn U S μ →
    IntegrableOn Y S μ → IntegrableOn W S μ →
    (∀ᵐ x ∂(surfaceMeasure E3).restrict S,
    (f x ≠ 0 → ∃ v : E3, ⟪p x,v⟫ = J x ∧ ⟪R x,v⟫ = ⟪p x,X x⟫ ∧
      ‖v‖^2 ≤ K*J x ∧ ‖X x-v‖^2 ≤ K*⟪R x-p x,X x-v⟫) ∧
    (x ∈ Ω → f x ≠ 0 → 0 < s x ∧ l ≤ a x ∧ a x ≤ K ∧
      ∃ γ : ℝ → E3, γ 0 = x ∧ HasDerivAt (s ∘ γ) 1 0 ∧
      HasDerivAt (Q ∘ γ) (Q x * ⟪Z x,e x⟫ + r x) 0 ∧
      (∀ᶠ u in 𝓝 0, f (γ u)^2 = Q (γ u) * bandPsi φ η t (s (γ u))) ∧
      HasDerivAt (g ∘ γ) ⟪gapBaseGradient S g x,e x⟫ 0)) →
      3/4 * X₂ + (svAreaFactor*l/4)*η*J₀.toReal ≤ ZX +
        ((∫ x in Ω, C x ∂μ) + |τ| * D * (∫ y in S, g y^2 / s y ∂μ)) +
        η * ((K+2)*N*W₀ + Z₂ + K^2*η^2*m) +
        (B + σ/(2*η))*W₁ + σ/2 * η^2*m ∧
      l/8 * η^2*m ≤ X₂ + η^2 * (2*K*N + l/4*(40/(k*d))^2) * W₀ := by
  intro Ω s e a b g G X R p J M E₁ U Y W T C W₀ m X₂ ZX Z₂ W₁ J₀ hE herr hT hG
    B D σ τ hσ hflux hC hU hY hW hgeom
  have hΩ : MeasurableSet Ω := measurableSet_fluxOmega hs hsel.1
  have hsub : Ω ⊆ S := fun _ h => h.1
  have hM : IntegrableOn M S μ := (flux_real_weights hs hsel hf (fun x hx hn =>
    (closedBall_subset_closedBall (by linarith only [hd'])).trans (hbuf x hx hn))).2.1
  have hE' (x : E3) : 0 ≤ fluxOrdinaryEnergy S f x := by unfold fluxOrdinaryEnergy; positivity
  have hn : 0 ≤ W₀ := integral_nonneg hE'
  have hg : (∫ x in S, (g x / s x)^2 ∂μ) ≤ η*m := by
    unfold m
    rw [← integral_const_mul]
    refine integral_mono hG (hM.const_mul _) fun x => ?_
    obtain ⟨hb,hb'⟩ := band_moment_slope hc hmon hl hr hη t (s x)
    have hb₀ : 0 ≤ b x := (half_pos hη).le.trans hb
    change (f x * √(b x) / s x)^2 ≤ η*(f x / s x)^2
    rw [mul_div_right_comm,mul_pow,sq_sqrt hb₀,mul_comm]
    exact mul_le_mul_of_nonneg_right hb' (sq_nonneg _)
  have hy : σ * (√W₁ * √(∫ y in S, (g y / s y)^2 ∂μ)) ≤
      σ/(2*η)*W₁ + σ/2 * η^2*m := by
    have hW₁ : 0 ≤ W₁ := integral_nonneg (fun _ => by unfold fluxOrdinaryEnergy; positivity)
    let q := ∫ y in S, (g y / s y)^2 ∂μ
    have hq : 0 ≤ q := integral_nonneg (fun _ => sq_nonneg _)
    have hh : 2*η*(√W₁ * √q) ≤ W₁ + η^3*m := by
      have h := sq_nonneg (√W₁ - η*√q)
      rw [sub_sq,mul_pow,sq_sqrt hW₁,sq_sqrt hq] at h
      linarith only [h,mul_le_mul_of_nonneg_left hg (sq_nonneg η)]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*η)).mp
    rw [mul_add]
    have heq : 2*η*(σ/(2*η)*W₁) = σ*W₁ := by
      rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_left hh hσ.le]
  have hcore : m - (∫ x in Ω, M x ∂μ) ≤ 2*(40/(k*d))^2 * W₀ := by
    have hu := hsel.2.2.2.2.2.2.2.2.2.2.1 f
    have hc : (∫⁻ x in S, fluxEnergy S f x ∂μ) = E W₀ :=
      (ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ hE')).symm
    have hi := hu.trans (mul_le_mul_right ((lintegral_mono_set sdiff_subset).trans_eq hc) _)
    unfold m
    rw [← setIntegral_sdiff hΩ hM hsub]
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hM.mono_set sdiff_subset)
      (ae_of_all _ (fun x => sq_nonneg (f x / s x))),ENNReal.ofReal_mul (by positivity)]
    simpa only [M,div_pow,s,Ω] using hi
  have hi {v : E3 → ℝ} (h : IntegrableOn v Ω μ) : IntegrableOn (Ω.indicator v) S μ :=
    ((integrable_indicator_iff hΩ).mpr h).integrableOn
  have h₁ : ∀ᵐ x ∂(surfaceMeasure E3).restrict S,
      η * (Ω.indicator T x + 3/4 * U x - (Y x + Ω.indicator C x)) -
        η^2 * (W x + K^2 * η^2 * M x) ≤ (K+2) * E₁ x ∧
      l/8 * η^2 * Ω.indicator M x - U x ≤ 2*K * E₁ x :=
    hgeom.mono fun x hx => band_moment_pair_point hc hmon hl hr hd hη hη' hl' hK t F S P
      d k f Q r Z x hx.1 hx.2
  have hu : IntegrableOn (fun x => Ω.indicator T x + 3/4 * U x) S μ :=
    (hi hT).add (hU.const_mul (3/4))
  have hv : IntegrableOn (fun x => Y x + Ω.indicator C x) S μ := hY.add (hi hC)
  have hw : IntegrableOn (fun x => W x + K^2 * η^2 * M x) S μ :=
    hW.add (hM.const_mul (K^2 * η^2))
  have hdiff : IntegrableOn (fun x => Ω.indicator T x + 3/4 * U x -
      (Y x + Ω.indicator C x)) S μ := hu.sub hv
  have h₂ := band_moment_defect_integral (S := S)
    (u := fun x => η * (Ω.indicator T x + 3/4 * U x - (Y x + Ω.indicator C x)) -
      η^2 * (W x + K^2 * η^2 * M x))
    ((hdiff.const_mul η).sub' (hw.const_mul (η^2)))
    (by positivity : 0 ≤ K+2) (by positivity : 0 ≤ η^2*(N*W₀)) herr (h₁.mono fun _ hx => hx.1)
  have h₃ := band_moment_defect_integral (S := S)
    (u := fun x => l/8 * η^2 * Ω.indicator M x - U x)
    (((hi (hM.mono_set hsub)).const_mul (l/8 * η^2)).sub' hU)
    (by positivity : 0 ≤ 2*K) (by positivity : 0 ≤ η^2*(N*W₀)) herr (h₁.mono fun _ hx => hx.2)
  rw [integral_sub (hdiff.const_mul η) (hw.const_mul (η^2)),integral_const_mul,
    integral_sub hu hv,integral_add (hi hT) (hU.const_mul (3/4)),integral_add hY (hi hC),
    integral_const_mul,integral_const_mul,integral_add hW (hM.const_mul (K^2 * η^2)),
    integral_const_mul,setIntegral_indicator hΩ,setIntegral_indicator hΩ,
    inter_eq_self_of_subset_right hsub] at h₂
  rw [integral_sub ((hi (hM.mono_set hsub)).const_mul (l/8 * η^2)) hU,integral_const_mul,
    setIntegral_indicator hΩ,inter_eq_self_of_subset_right hsub] at h₃
  constructor
  · have hp : (∫ x in Ω, T x ∂μ) + 3/4 * X₂ ≤ ZX + (∫ x in Ω, C x ∂μ) +
        η * ((K+2)*N*W₀ + Z₂ + K^2*η^2*m) := by
      apply (mul_le_mul_iff_right₀ hη).mp
      unfold X₂ ZX Z₂ m
      linarith only [h₂]
    linarith only [hp,hy,hflux]
  unfold X₂
  linarith only [h₃,mul_le_mul_of_nonneg_left hcore
    (by positivity : 0 ≤ l/8*η^2)]

/-- Sum the signed and lower estimates over the partition used for
the moment. The chosen coefficient a must fit both positive gains.
The coefficient B of the energy of f√b may depend on σ. -/
theorem band_moment_signs_sum {η ξ σ l K N d k B a L C H C₀ C₁ Q : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (hl : 0 < l) (hK : 0 < K) (hN : 0 ≤ N)
    (hB : 0 ≤ B) (ha : a ≤ svAreaFactor*l/4) (ha' : a ≤ l/8) (hQ : 0 ≤ Q)
    (F : Finset ℕ) (X P T W₀ W₁ Z₂ M R : ℕ → ℝ)
    (hT : ∀ n ∈ F, 0 ≤ T n) (hM : ∀ n ∈ F, 0 ≤ M n) :
    let m := ∑ n ∈ F, M n
    let E₀ := Q + η^2*m
    let D := 2*K*N + l/4*(40/(k*d))^2
    let A := η*((K+2)*N + 1 + B) + σ/2
    (∀ n ∈ F,
      3/4 * X n + (svAreaFactor*l/4)*η*T n ≤ P n + R n +
        η * ((K+2)*N*W₀ n + Z₂ n + K^2*η^2*M n) +
        (B + σ/(2*η))*W₁ n + σ/2 * η^2*M n ∧
      l/8 * η^2*M n ≤ X n + η^2 * D * W₀ n) →
    (∑ n ∈ F, W₀ n) ≤ H*E₀ + C₀ →
    (∑ n ∈ F, Z₂ n) ≤ H*E₀ + C₀ →
    (∑ n ∈ F, W₁ n) ≤ η*(H*E₀ + C₀) →
    (∑ n ∈ F, R n) ≤ ξ/8*E₀ + C₁ →
    A*H + (η*K^2 + σ/2) ≤ ξ/8 → A*C₀ + C₁ ≤ C →
    D*H ≤ L → η^2*D*C₀ ≤ C →
      3/4 * (∑ n ∈ F, X n) + a*η*(∑ n ∈ F, T n) ≤
        (∑ n ∈ F, P n) + ξ/4*(Q + η^2*m) + C ∧
      a*η^2*m ≤ (∑ n ∈ F, X n) + L*η^2*(Q + η^2*m) + C := by
  intro m E₀ D A hs h₀ hZ h₁ hR hsmall hC hL hC'
  have hm : 0 ≤ m := Finset.sum_nonneg hM
  have he : 0 ≤ E₀ := by unfold E₀; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  have hu := Finset.sum_le_sum (s := F) (fun n hn => (hs n hn).1)
  have hv := Finset.sum_le_sum (s := F) (fun n hn => (hs n hn).2)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hu hv
  change 3/4 * (∑ n ∈ F, X n) + a*η*(∑ n ∈ F, T n) ≤
        (∑ n ∈ F, P n) + ξ/4*E₀ + C ∧
    a*η^2*m ≤ (∑ n ∈ F, X n) + L*η^2*E₀ + C
  constructor
  · have h₁' := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ B + σ/(2*η))
    rw [← mul_assoc (B + σ/(2*η)),add_mul B _ η,show σ/(2*η)*η = σ/2 by field_simp] at h₁'
    have h₂ : η^2*m ≤ E₀ := le_add_of_nonneg_left hQ
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ η*K^2 + σ/2)
    have h₄ := mul_le_mul_of_nonneg_right ha (mul_nonneg hη.le (Finset.sum_nonneg hT))
    unfold A at hsmall hC
    linarith only [hu,hR,h₁',h₃,h₄,hC,mul_le_mul_of_nonneg_right hsmall he,
      mul_le_mul_of_nonneg_left hZ hη.le,
      mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ η*((K+2)*N))]
  linarith only [hv,hC',mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ η^2*m),
    mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ η^2*E₀),
    mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ η^2*D)]

/-- Sum the actual jump terms over the rescaled windows. The incoming
traces and the flux sign use the very same T. The remaining bulk
estimate is before the application of Young on the interface. -/
theorem band_moment_test {φ : ℝ → ℝ} {η ξ A H d k B m D C L C₀ C₁ : ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η) (hξ : 0 < ξ) (hd : 0 < d)
    (hB : 0 ≤ B) (hm : 0 ≤ m) (t : ℝ) (F : Finset ℕ)
    (S V K P : ℕ → Set E3) (R : ℕ → E3 → ℝ × ℝ → E3 × E3)
    (T₀ : ℕ → E3 → ℝ → ℝ) (f u v : ℕ → E3 → ℝ) (Y : ℕ → E3 → E3)
    (N : ℕ → Set ℕ) (γ : ∀ n, N n → ℝ → E3) (I : ∀ n, N n → Set ℝ)
    (hsel : ∀ n ∈ F, FluxTurnSelection (S n) (V n) (K n) H d k (P n) (R n) (T₀ n))
    (hf : ∀ n ∈ F, LocallyLipschitzOn (S n) (f n))
    (hbuf : ∀ n ∈ F, ∀ x ∈ S n, f n x ≠ 0 → closedBall x (30*d) ⊆ V n) :
    let s := fun n => fluxRadius (S n) (P n) d k
    let T := ∑ n ∈ F, (fluxTraceSum (fluxContributing (S n) (P n) (V n) d k)
      (R n) (T₀ n) (fun x => f n x^2 / s n x)).toReal
    let ψ := bandPsi φ η t
    let j := fun n x => |ψ (s n x * exp (u n x)) - ψ (s n x * exp (v n x))| / ψ (s n x)
    let w := fun n x => f n x^2 * s n x * ‖Y n x‖^2
    let J := fun n => ∑' i, ∫⁻ r in I n i, E (f n (γ n i r)^2 * ‖Y n (γ n i r)‖ *
      j n (γ n i r) * ‖deriv (γ n i) r‖)
    let W := fun n => ∑' i, ∫⁻ r in I n i, fluxWeightedDensity (S n) (s n) (w n) (γ n i) r
    let b := η * ((A*exp (η*A))^2 / (4*ξ))
    (∀ n ∈ F, FluxTraceArcs (S n) (s n) (f n) (γ n) (I n)) →
    (∀ n ∈ F, ∀ x ∈ fluxInterface (S n) (s n), ¬ fluxVertex (S n) (s n) x → f n x ≠ 0 →
      |u n x| ≤ A ∧ |v n x| ≤ A ∧
        |u n x - v n x| ≤ A * Metric.diam (fluxIncoming (S n) (s n) x)) →
    (∀ n ∈ F, W n < ⊤) →
    (∑ n ∈ F, (W n).toReal) ≤ L*(B+η^2*m) + C₀ →
    b*L ≤ ξ/2 → b*C₀ + C₁ ≤ C →
    B ≤ √B*D + ξ/2*(B + η^2*m) + C₁ + (∑ n ∈ F, (J n).toReal) →
      (∀ n ∈ F, J n < ⊤) ∧ B ≤ √B*D + ξ*(B + η^2*m + η*T) + C := by
  intro s T ψ j w J W b hg hcorr hfin ht hsmall hC hbulk
  have hn (n) (hn : n ∈ F) :=
    band_moment_interface_real hc hmon hl hr hη hξ hd (hsel n hn) (hf n hn) (hbuf n hn)
      (hg n hn) (u n) (v n) (Y n) t (hcorr n hn) (hfin n hn)
  have hj : (∑ n ∈ F, (J n).toReal) ≤ b*(∑ n ∈ F, (W n).toReal) + η*ξ*T := by
    unfold T
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n hi => (hn n hi).2
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨fun n hi => (hn n hi).1,?_⟩
  linarith only [hj,hbulk,mul_le_mul_of_nonneg_left ht hb,hC,
    mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ B+η^2*m)]

end RemovableSingularityLean.Weights
