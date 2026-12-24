/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentRadial
public import RemovableSingularityLean.Weights.BandMomentFan
import RemovableSingularityLean.IntrinsicFlux.FluxScaledGauss
import RemovableSingularityLean.OneSidedCurvature.MassPatch
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The discontinuous test from the interior field energies

§7. Sum the actual surface energies, including the first
derivatives of the field and the ordinary test energy. Choose the upper
bound on the patch radius before the flux selection and the upper bound
on the exponent before any window or additive error. Only absolute
continuity on active rays is used for the trace.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Metric MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "U" => ball (0 : E3) 1

private theorem band_moment_dc_sum {H d k M G L₀ L₁ C₀ C₁ Q : ℝ} (hd : 0 < d)
    (hd' : d ≤ 1/8) (hk : 0 < k) (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (N : Finset ℕ) (S V K P W : ℕ → Set E3) (R : ℕ → E3 → ℝ × ℝ → E3 × E3)
    (T₀ : ℕ → E3 → ℝ → ℝ) (f : ℕ → E3 → ℝ) (Y : ℕ → E3 → E3) (D : ℕ → E3 → ℝ)
    (hs : ∀ n ∈ N, embedded_surface (S n)) (hp : ∀ n ∈ N, proper_in (S n) (W n))
    (ho : ∀ n ∈ N, IsOpen (W n)) (hK : ∀ n ∈ N, K n ⊆ ball (0:E3) (1/4))
    (hsel : ∀ n ∈ N, FluxTurnSelection (S n) (V n) (K n) H d k (P n) (R n) (T₀ n))
    (hf : ∀ n ∈ N, LocallyLipschitzOn (S n) (f n))
    (hGauss : ∀ n ∈ N, ∀ x ∈ S n, x ∈ closedBall (0:E3) (1/2) → massGauss (S n) x ≤ G) :
    let Z := fun n => fluxContributing (S n) (P n) (V n) d k
    let s := fun n => fluxRadius (S n) (P n) d k
    let w := fun n x => f n x^2 * s n x * ‖Y n x‖^2
    let g := fun n x => f n x^2 * (‖Y n x‖^2 + s n x^2 * D n x^2)
    let e := fun n => fluxOrdinaryEnergy (S n) (f n)
    (∀ n ∈ N, ∀ x ∈ S n, f n x ≠ 0 → s n x * ‖Y n x‖ ≤ M) →
    (∀ n ∈ N, IntegrableOn (g n) (S n) μ ∧ IntegrableOn (e n) (S n) μ) →
    (∀ n ∈ N, ∀ p ∈ Z n, let l := k * cappedRadius (S n) d p / 20
      ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → f n (R n p (T₀ n p θ,θ)).1 ≠ 0 →
      let y := fun t => ‖Y n (R n p (t,θ)).1‖
      AbsolutelyContinuousOnInterval y l (T₀ n p θ) ∧
      ∀ᵐ t : ℝ, t ∈ Ioo l (T₀ n p θ) → |deriv y t| ≤ D n (R n p (t,θ)).1) →
    (∑ n ∈ N, ∫ x in S n, g n x ∂μ) ≤ L₀*Q + C₀ →
    (∑ n ∈ N, ∫ x in S n, e n x ∂μ) ≤ L₁*Q + C₁ →
    (∑ n ∈ N, (fluxTraceSum (Z n) (R n) (T₀ n) (w n)).toReal) ≤
      64/svAreaFactor*(L₀+M^2*L₁)*Q + 64/svAreaFactor*(C₀+M^2*C₁) := by
  intro Z s w g e hM hi hY hg he
  let a := 64/svAreaFactor
  have ha : 0 < a := div_pos (by norm_num) svAreaFactor_pos
  have h (n) (hn : n ∈ N) :
      (fluxTraceSum (Z n) (R n) (T₀ n) (w n)).toReal ≤
        a * ((∫ x in S n, g n x ∂μ) + M^2 * ∫ x in S n, e n x ∂μ) := by
    obtain ⟨hu,hv⟩ := hi n hn
    have hh := band_moment_radial (Y := Y n) (D := D n) (hs n hn) (hp n hn) (ho n hn)
      hd hd' hk (hK n hn) (hsel n hn) hG hsmall (hGauss n hn) (hf n hn)
      (hM n hn) (hu.add (hv.const_mul (M^2))) (hY n hn)
    unfold a
    rw [← integral_const_mul,← integral_add hu (hv.const_mul _),
      div_mul_eq_mul_div,le_div_iff₀' svAreaFactor_pos]
    exact hh
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (add_le_add hg (mul_le_mul_of_nonneg_left he
    (sq_nonneg M))) ha.le).trans_eq (by unfold a; ring)

theorem band_moment_test_dc {F : E3 → E3 → ℝ} {l : ℝ} (hl₀ : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hreg : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r A : ℝ, 0 < r ∧ 0 < A ∧ ∀ {M ξ L₀ L₁ : ℝ}, 0 < ξ → 0 ≤ L₀ → 0 ≤ L₁ →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ {φ : ℝ → ℝ} {η H d k B m D C₀ C₁ C₂ : ℝ},
    ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
    (∀ x, 0 ≤ x → φ x = 1) → η ∈ Ioc (0:ℝ) η₀ → d ∈ Ioc (0:ℝ) r →
    0 < k → 0 ≤ B → 0 ≤ m →
    ∀ (t : ℝ) (N : Finset ℕ) (c : ℕ → E3) (τ : ℕ → ℝ)
      (S V K P W : ℕ → Set E3) (R : ℕ → E3 → ℝ × ℝ → E3 × E3)
      (T₀ : ℕ → E3 → ℝ → ℝ) (f : ℕ → E3 → ℝ) (Y : ℕ → E3 → E3) (D₁ : ℕ → E3 → ℝ),
    let I := fun n (x : E3) => F (c n + τ n • x)
    (∀ n ∈ N, ‖c n‖ + |τ n| / 2 ≤ 1 / 2) →
    (∀ n ∈ N, embedded_surface (S n)) → (∀ n ∈ N, proper_in (S n) (W n)) →
    (∀ n ∈ N, IsOpen (W n)) → (∀ n ∈ N, stationary (N := E3) (I n) (S n) (W n)) →
    (∀ n ∈ N, K n ⊆ ball (0:E3) (1/4)) → (∀ n ∈ N, S n ∩ V n ⊆ K n) →
    (∀ n ∈ N, FluxTurnSelection (S n) (V n) (K n) H d k (P n) (R n) (T₀ n)) →
    (∀ n ∈ N, LocallyLipschitzOn (S n) (f n)) →
    (∀ n ∈ N, ∀ x ∈ S n, f n x ≠ 0 → closedBall x (30*d) ⊆ V n) →
    let s := fun n => fluxRadius (S n) (P n) d k
    let Z := fun n => fluxContributing (S n) (P n) (V n) d k
    let a := fun n => fluxTraceSum (Z n) (R n) (T₀ n)
    let T := ∑ n ∈ N, (a n (fun x => f n x^2 / s n x)).toReal
    let ψ := bandPsi φ η t
    let q := fun n => bandMomentJump (I n) (S n) (P n) d k ψ
    let J := fun n => a n (fun x => f n x^2 * ‖Y n x‖ * q n x)
    let g := fun n x => f n x^2 * (‖Y n x‖^2 + s n x^2 * D₁ n x^2)
    let e := fun n => fluxOrdinaryEnergy (S n) (f n)
    let Q := B + η^2*m
    let b := η * ((A*exp (η*A))^2 / (4*ξ))
    (∀ n ∈ N, ∀ x ∈ S n, f n x ≠ 0 → s n x * ‖Y n x‖ ≤ M) →
    (∀ n ∈ N, IntegrableOn (g n) (S n) μ ∧ IntegrableOn (e n) (S n) μ) →
    (∀ n ∈ N, ∀ p ∈ Z n, let u := k * cappedRadius (S n) d p / 20
      ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → f n (R n p (T₀ n p θ,θ)).1 ≠ 0 →
      let y := fun v => ‖Y n (R n p (v,θ)).1‖
      AbsolutelyContinuousOnInterval y u (T₀ n p θ) ∧
      ∀ᵐ v : ℝ, v ∈ Ioo u (T₀ n p θ) → |deriv y v| ≤ D₁ n (R n p (v,θ)).1) →
    (∑ n ∈ N, ∫ x in S n, g n x ∂μ) ≤ L₀*Q + C₀ →
    (∑ n ∈ N, ∫ x in S n, e n x ∂μ) ≤ L₁*Q + C₁ →
    B ≤ √B*D + ξ/2*Q + C₂ + (∑ n ∈ N, (J n).toReal) →
      (∀ n ∈ N, J n < ⊤) ∧
        B ≤ √B*D + ξ*(Q + η*T) + (b*(64/svAreaFactor*(C₀+M^2*C₁)) + C₂) := by
  obtain ⟨G,hG,hgauss⟩ := flux_scaled_gauss hl₀ hb (fun y _ => hh y) hreg hell
  obtain ⟨A,hA,hjump⟩ := band_moment_test_scaled hl₀ hh hreg hell
  let r := min (1/8:ℝ) (1/(32*(1+G)))
  refine ⟨r,A,by unfold r; positivity,hA,?_⟩
  intro M ξ L₀ L₁ hξ hL₀ hL₁
  let L := 64/svAreaFactor*(L₀+M^2*L₁)
  let a₀ := (A*exp A)^2/(4*ξ)
  have hL : 0 ≤ L := mul_nonneg (div_nonneg (by norm_num) svAreaFactor_pos.le) (by positivity)
  have ha : 0 ≤ a₀ := by unfold a₀; positivity
  refine ⟨min 1 (ξ/(2*(1+a₀*L))),by positivity,?_⟩
  intro φ η H d k B m D C₀ C₁ C₂ hc hmon hl hr hη hd hk hB hm t N c τ S V K P W R T₀ f Y D₁
    I hscale hs hp ho hstat hK hv hsel hf hbuf s Z a T ψ q J g e Q b hM hi hY hg he hbulk
  obtain ⟨hd',hd₀⟩ := le_min_iff.mp hd.2
  have hd₁ := (le_div_iff₀ (by positivity : 0 < 32*(1+G))).mp hd₀
  have hsmall : G * (2*d)^2 ≤ 1/8 := by
    have hu : d^2 ≤ d := by
      rw [sq]
      exact mul_le_of_le_one_right hd.1.le (hd'.trans (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hu hG,hd₁,hd.1]
  have hG' (n) (hn : n ∈ N) := hgauss (hscale n hn) (hs n hn)
    (massStationary.of_open (ho n hn) (hp n hn).1 (hstat n hn))
  have ht := band_moment_dc_sum hd.1 hd' hk hG hsmall N S V K P W R T₀ f Y D₁
    hs hp ho hK hsel hf hG' hM hi hY hg he
  have hV (n) (hn : n ∈ N) : S n ∩ V n ⊆ closedBall (0:E3) (1/2) :=
    ((hv n hn).trans (hK n hn)).trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num)))
  have hb' : b*L ≤ ξ/2 := by
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hη.2
    have h₃ := (le_div_iff₀ (by positivity : 0 < 2*(1+a₀*L))).mp h₂
    have h₄ : (A*exp (η*A))^2 / (4*ξ) ≤ a₀ :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_of_le_one_left hA.le h₁)) hA.le) 2)
        (by positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hη.1.le) hL).trans
      (by linarith only [h₃,hη.1])
  obtain ⟨hfin,hout⟩ := hjump hc hmon hl hr hη.1 hξ hd.1 hB hm t N c τ S V K P R T₀ f Y
    hscale hs hV hsel hf hbuf (fun n hn => ⟨M,fun x hx _ => hM n hn x hx.1⟩)
    ht hb' le_rfl hbulk
  exact ⟨fun n hn => (hfin n hn).2,hout⟩

end RemovableSingularityLean.Weights
