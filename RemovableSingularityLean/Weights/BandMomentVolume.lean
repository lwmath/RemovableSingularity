/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCoefficients
public import RemovableSingularityLean.IntrinsicFlux.FluxAdjustedComparable
import RemovableSingularityLean.IntrinsicFlux.FluxTurnCurvature
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The volume terms of the discontinuous test

§7. Sum the signed pairing before Cauchy–Schwarz.
The scalar first residual and the negative part of the potential
are paid for in L¹. All integrals use the original surface measure
in each annulus. Integration by parts with the interface contribution
is a separate input.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Metric MeasureTheory IntrinsicFlux
open OneSidedCurvature LocalGeometry
open scoped RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

private theorem band_moment_integrate {S : Set E3} {A X D U W V R H : E3 → ℝ}
    (a b c d : ℝ)
    (hA : IntegrableOn A S μ) (hX : IntegrableOn X S μ) (hD : IntegrableOn D S μ)
    (hU : IntegrableOn U S μ) (hW : IntegrableOn W S μ) (hV : IntegrableOn V S μ)
    (hR : IntegrableOn R S μ) (hH : IntegrableOn H S μ)
    (h : ∀ᵐ x ∂(surfaceMeasure E3).restrict S,
      (∀ t : ℝ, 2*t*V x ≤ t^2*A x + D x) ∧
      A x ≤ U x - W x + V x + a*(A x + X x + D x) + b*A x + c*R x + d*H x) :
    let I := fun g : E3 → ℝ => ∫ x in S, g x ∂μ
    (∀ t : ℝ, 2*t*I V ≤ t^2*I A + I D) ∧
      I A ≤ I U - I W + I V + a*(I A + I X + I D) + b*I A + c*I R + d*I H := by
  intro I
  constructor
  · intro t
    unfold I
    rw [← integral_const_mul,← integral_const_mul,← integral_add (hA.const_mul _) hD]
    exact integral_mono_ae (hV.const_mul _) ((hA.const_mul _).add hD)
      (h.mono fun _ hx => hx.1 t)
  have he := ((hA.add hX).add hD).const_mul a
  have h₀ := (hU.sub hW).add hV
  have h₁ := h₀.add he
  have h₂ := h₁.add (hA.const_mul b)
  have h₃ := h₂.add (hR.const_mul c)
  have ht := integral_mono_ae hA (h₃.add (hH.const_mul d)) (h.mono fun _ hx => hx.2)
  rw [integral_add' h₃ (hH.const_mul _),integral_add' h₂ (hR.const_mul _),
    integral_add' h₁ (hA.const_mul _),integral_add' h₀ he,integral_add' (hU.sub hW) hV,
    integral_sub' hU hW,integral_const_mul,integral_add' (hA.add hX) hD,integral_add' hA hX,
    integral_const_mul,integral_const_mul,integral_const_mul] at ht
  exact ht

private theorem band_moment_cauchy {B D V : ℝ} (hb : 0 ≤ B)
    (h : ∀ t : ℝ, 2*t*V ≤ t^2*B + D) : V ≤ √B*√D := by
  have h' := discrim_le_zero (a := B) (b := -(2*V)) (c := D) fun t => by
    linarith only [h t]
  rw [discrim] at h'
  rw [← sqrt_mul hb]
  exact le_sqrt_of_sq_le (by linarith only [h'])

private theorem band_moment_integrate_sum {B m L η ξ L₀ C₀ C₁ C₂ : ℝ}
    (hB : 0 ≤ B) (hm : 0 ≤ m) (hη : 0 < η) (hξ : 0 < ξ) (hL : 0 ≤ L)
    (N : Finset ℕ) (A X D U W V R H J : ℕ → ℝ)
    (h : ∀ n ∈ N, (∀ t : ℝ, 2*t*V n ≤ t^2*A n + D n) ∧
      A n ≤ U n - W n + V n + 2*(η*exp L*L)*(A n + X n + D n) + ξ/8*A n +
        exp L*R n + (2*(exp L)^2/ξ)*H n) :
    let Q := B + η^2*m
    let d := √(∑ n ∈ N, D n)
    let v := ξ/(8*(exp L + 2*(exp L)^2/ξ))
    let C := 2*(η*exp L*L)*C₀ + exp L*C₁ + (2*(exp L)^2/ξ)*C₂
    2*(η*exp L*L)*L₀ ≤ ξ/4 →
    (∑ n ∈ N, A n) = B →
    B + (∑ n ∈ N, X n) + (∑ n ∈ N, D n) ≤ L₀*Q + C₀ →
    (∑ n ∈ N, R n) ≤ v*Q + C₁ →
    (∑ n ∈ N, H n) ≤ v*Q + C₂ →
    (∑ n ∈ N, U n) ≤ (∑ n ∈ N, W n) + (∑ n ∈ N, J n) →
      B ≤ √B*d + ξ/2*Q + C + (∑ n ∈ N, J n) := by
  intro Q d v C hsmall hA hX hR hH hJ
  have hq : B ≤ Q := le_add_of_nonneg_right (by positivity)
  have hc : (∑ n ∈ N, V n) ≤ √B*d := by
    refine band_moment_cauchy hB fun t => ?_
    have ht := Finset.sum_le_sum (s := N) (fun n hn => (h n hn).1 t)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hA] at ht
    exact ht
  have hh := Finset.sum_le_sum (s := N) (fun n hn => (h n hn).2)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hA] at hh
  have hv : v*(8*(exp L + 2*(exp L)^2/ξ)) = ξ := div_mul_cancel₀ _ (by positivity)
  have hcost : exp L*(v*Q) + (2*(exp L)^2/ξ)*(v*Q) = ξ/8*Q := by
    linarith only [congrArg (fun z => z*Q) hv]
  have h₀ := mul_le_mul_of_nonneg_right hsmall (hB.trans hq)
  have h₁ := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 2*(η*exp L*L))
  have h₂ := mul_le_mul_of_nonneg_left hR (exp_pos L).le
  have h₃ := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 2*(exp L)^2/ξ)
  unfold C
  linarith only [hh,hc,hJ,h₀,h₁,h₂,h₃,hcost,mul_le_mul_of_nonneg_left hq hξ.le]

/-- The volume contribution with the actual radii supplied by each
flux selection. The index attaining B is fixed throughout the sum.
The constant L depends only on the integrand and ellipticity. -/
theorem band_moment_volume {F : E3 → E3 → ℝ} {l : ℝ} (hl₀ : 0 < l)
    (hb : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hreg : ∀ y ∈ ball (0:E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ L : ℝ, 0 < L ∧ ∀ {φ : ℝ → ℝ} {η ξ H d k B m C L₀ C₀ C₁ C₂ : ℝ},
    ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
    (∀ x, 0 ≤ x → φ x = 1) → (∀ x, deriv φ x ≤ 2) → η ∈ Ioc (0:ℝ) 1 →
    0 < ξ → 0 < d → 0 < k → 0 ≤ B → 0 ≤ m → 0 ≤ C → 2*(η*exp L*L)*L₀ ≤ ξ/4 →
    ∀ (t : ℝ) (N : Finset ℕ) (c : ℕ → E3) (τ : ℕ → ℝ)
      (S V K P : ℕ → Set E3) (R : ℕ → E3 → ℝ × ℝ → E3 × E3)
      (T₀ : ℕ → E3 → ℝ → ℝ) (f A q u r₁ : ℕ → E3 → ℝ)
      (Y Z H₀ : ℕ → E3 → E3) (J : ℕ → ℝ),
    (∀ n ∈ N, ‖c n‖ + |τ n| / 2 ≤ 1 / 2) →
    (∀ n ∈ N, embedded_surface (S n)) →
    (∀ n ∈ N, K n ⊆ ball (0:E3) (1/4)) → (∀ n ∈ N, S n ∩ V n ⊆ K n) →
    (∀ n ∈ N, FluxTurnSelection (S n) (V n) (K n) H d k (P n) (R n) (T₀ n)) →
    (∀ n ∈ N, ∀ x ∈ S n, f n x ≠ 0 → closedBall x (30*d) ⊆ V n) →
    let I := fun n (x : E3) => F (c n + τ n • x)
    let s := fun n => fluxRadius (S n) (P n) d k
    let r := fun n => fluxAdjustedRadius (I n) (S n) (P n) d k
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t
    let ρ := fun n x => ψ (r n x) / ψ (s n x)
    let ν := fun n x => gapBaseNormal (S n) x x
    let T := fun n x => joP (I n) (x,ν n x)
    let G := fun n => gapBaseGradient (S n) (fun y => log (r n y))
    let X := fun n x => b (s n x) • G n x
    let D := fun n x => Z n x - X n x
    let A₁ := fun n x => f n x^2*A n x
    let X₁ := fun n x => f n x^2*T n x (X n x) (X n x)
    let D₂ := fun n x => f n x^2*T n x (D n x) (D n x)
    let V₁ := fun n x => f n x^2*T n x (Y n x) (D n x)
    let R₁ := fun n x => f n x^2*(C+|r₁ n x|)
    let H₁ := fun n x => if f n x = 0 then 0 else T n x (H₀ n x) (H₀ n x)
    let U₁ := fun n x => ρ n x*(A₁ n x + f n x^2*(q n x+u n x+r₁ n x))
    let W₁ := fun n x => ρ n x*(f n x^2*T n x (Y n x) (Z n x - b (r n x) • G n x) +
      f n x*T n x (Y n x) (H₀ n x))
    let total := fun g : ℕ → E3 → ℝ => ∑ n ∈ N, ∫ x in S n, g n x ∂μ
    let Q := B + η^2*m
    let v := ξ/(8*(exp L + 2*(exp L)^2/ξ))
    let C₃ := 2*(η*exp L*L)*C₀ + exp L*C₁ + (2*(exp L)^2/ξ)*C₂
    (∀ n ∈ N, ∀ᵐ x ∂(surfaceMeasure E3).restrict (S n), f n x ≠ 0 →
      ⟪ν n x,Y n x⟫ = 0 ∧ ⟪ν n x,Z n x⟫ = 0 ∧ ⟪ν n x,H₀ n x⟫ = 0 ∧
      T n x (Y n x) (Y n x) ≤ A n x ∧ -C ≤ q n x ∧ 0 ≤ u n x) →
    (∀ n ∈ N, IntegrableOn (A₁ n) (S n) μ ∧ IntegrableOn (X₁ n) (S n) μ ∧
      IntegrableOn (D₂ n) (S n) μ ∧ IntegrableOn (U₁ n) (S n) μ ∧
      IntegrableOn (W₁ n) (S n) μ ∧ IntegrableOn (V₁ n) (S n) μ ∧
      IntegrableOn (R₁ n) (S n) μ ∧ IntegrableOn (H₁ n) (S n) μ) →
    total A₁ = B → B + total X₁ + total D₂ ≤ L₀*Q + C₀ →
    total R₁ ≤ v*Q + C₁ → total H₁ ≤ v*Q + C₂ →
    total U₁ ≤ total W₁ + (∑ n ∈ N, J n) →
      B ≤ √B*√(total D₂) + ξ/2*Q + C₃ + (∑ n ∈ N, J n) := by
  obtain ⟨K₀,hK₀,hcmp⟩ := flux_adjusted_comparable hl₀ hb (fun y _ => hh y) hreg hell
  let L := 1 + |log K₀|
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro φ η ξ H d k B m C L₀ C₀ C₁ C₂ hc hmon hl hr hd hη hξ hd₀ hk hB hm hC hsmall
    t N c τ S V K P R T₀ f A q u r₁ Y Z H₀ J hscale hs hK hv hsel hbuf
    I s r ψ b ρ ν T G X D A₁ X₁ D₂ V₁ R₁ H₁ U₁ W₁ total Q v C₃ hgeom hi hA hX hR hH hJ
  let int := fun g : ℕ → E3 → ℝ => fun n => ∫ x in S n, g n x ∂μ
  refine band_moment_integrate_sum hB hm hη.1 hξ hL.le N (int A₁) (int X₁) (int D₂)
    (int U₁) (int W₁) (int V₁) (int R₁) (int H₁) J ?_ hsmall hA hX hR hH hJ
  intro n hn
  obtain ⟨ha,hx,hd₂,hu,hw,hv₁,hr₁,hh₁⟩ := hi n hn
  refine band_moment_integrate _ _ _ _ ha hx hd₂ hu hw hv₁ hr₁ hh₁ ?_
  filter_upwards [hgeom n hn,ae_restrict_mem (measurableSet_gap_surface (hs n hn))]
    with x h hx
  by_cases hf : f n x = 0
  · simp [A₁,X₁,D₂,V₁,U₁,W₁,R₁,H₁,hf]
  obtain ⟨hy,hz,hH₀,hay,hq,hu'⟩ := h hf
  have hxv : x ∈ S n ∩ V n := ⟨hx,hbuf n hn x hx hf (mem_closedBall_self (by positivity))⟩
  have hx' : x ∈ ball (0:E3) 1 := ball_subset_ball (by norm_num) (hK n hn (hv n hn hxv))
  obtain ⟨_,_,hreg',hell'⟩ := flux_scale_inputs hb (fun y _ => hh y) hreg hell (hscale n hn)
  have hn' : ‖ν n x‖ = 1 := norm_gapBaseNormal (hs n hn) hx
  have hn₀ : ν n x ≠ 0 := norm_ne_zero_iff.mp (hn'.trans_ne one_ne_zero)
  have hg : ⟪ν n x,G n x⟫ = 0 := by
    unfold G gapBaseGradient
    change ‖gapBaseNormal (S n) x x‖ = 1 at hn'
    rw [NormedSpace.normalize_eq_self_of_norm_eq_one hn']
    exact tube_proj_tangent hn' _
  obtain ⟨hr',hlo,hup⟩ := hcmp (c n) (τ n) (hscale n hn) (hs n hn) hd₀ hk
    (hK n hn) (hsel n hn) x hxv
  have hs' : 0 < s n x := ((flux_turn_curvature (hs n hn) (hsel n hn)).2.1 x hxv).1
  have hlog : |log (r n x) - log (s n x)| ≤ L := by
    have hl' : log (s n x/K₀) ≤ log (r n x) := log_le_log (div_pos hs' hK₀) hlo
    have hu'' : log (r n x) ≤ log (s n x*K₀) := log_le_log hr' hup
    rw [log_div hs'.ne' hK₀.ne'] at hl'
    rw [log_mul hs'.ne' hK₀.ne'] at hu''
    unfold L
    exact abs_le.mpr (by constructor <;> linarith only [hl',hu'',le_abs_self (log K₀)])
  have he : H₁ n x = T n x (H₀ n x) (H₀ n x) := ite_eq_right hf
  rw [he]
  exact band_moment_bulk_point (F := I n) (x := x) (N := ν n x) (r₁ := r₁ n x)
    hc hmon hl hr hd hη.1 hη.2 hs' hr' hlog hξ t (f n x) (hreg' x hx' _ hn₀)
    (fun w h => (mul_nonneg hl₀.le (sq_nonneg _)).trans (hell' x hx' _ hn' w h))
    hy hz hg hH₀ hay hC hq hu'

end RemovableSingularityLean.Weights
