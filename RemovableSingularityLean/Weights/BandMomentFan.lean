/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentArrival
public import RemovableSingularityLean.Weights.BandMomentSigns
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The discontinuous test on the selected fans

§7. Use the actual two values of the adjusted radius.
Both interface costs can now be supplied as angular integrals on
the same fans as the signed flux. The pointwise field bound is only
used for finiteness. Its constant need not be uniform. The field Y
here is the vector in the boundary flux, so a tensor factor can be
included in it before taking the norm.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Metric MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "E" => ENNReal.ofReal
local notation "U" => ball (0 : E3) 1

private theorem band_moment_fan_weights {S V K P : Set E3} {H d k : ℝ} (hd : 0 < d)
    {R : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
    (hsel : FluxTurnSelection S V K H d k P R T)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) (Y : E3 → E3) :
    let s := fluxRadius S P d k
    let J := fluxTraceSum (fluxContributing S P V d k) R T
    let w := fun x => f x^2 * s x * ‖Y x‖^2
    (∃ C : ℝ, ∀ x ∈ fluxInterface S s, ¬ fluxVertex S s x → f x ≠ 0 → s x * ‖Y x‖ ≤ C) →
      (∀ a : E3 → ℝ, (∀ x ∈ S, f x = 0 → a x = 0) → FluxWeightedTrace S s f a (J a)) ∧
        J w < ⊤ := by
  intro s J w hY
  obtain ⟨C,hC⟩ := hY
  obtain ⟨_,_,_,_,_,_,_,_,_,hs,_,_,htr,_,⟨_,_,_,hn,hfib⟩,hfan,_,_,htest⟩ := hsel
  have hb (x) (hx : x ∈ S) (hx' : f x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hbuf x hx hx')
  have hv (x) (hx : x ∈ S) (hx' : f x ≠ 0) : x ∈ V :=
    hbuf x hx hx' (mem_closedBall_self (by positivity))
  have hm (a : E3 → ℝ) (ha : ∀ x ∈ S, f x = 0 → a x = 0) :
      FluxWeightedTrace S s f a (J a) := by
    refine flux_weighted_trace htr hf.continuousOn hv ha ?_ hn ?_
    · intro q hq
      exact ((hfan q.1 hq.1).2.2.2.2 q.2 hq.2).2.2.1
    intro x hx
    obtain ⟨hb',hg⟩ := hfib x hx.1 (hb _ hx.1.1 hx.2.2)
    exact ⟨hb',hg hx.2.1⟩
  obtain ⟨h₀,hfin,_⟩ := (htest hf hb).1
  obtain ⟨N,γ,I,hg⟩ := h₀.1
  refine ⟨hm,lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (a := E (C^2)) ENNReal.ofReal_lt_top hfin)⟩
  rw [← (hm w (fun x _ hx => by simp [w,hx])).2 hg,← h₀.2 hg,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (hg.2.2 i).1 fun r hr => ?_
  let x := γ i r
  have hx : x ∈ {y ∈ fluxInterface S s | ¬ fluxVertex S s y ∧ f y ≠ 0} := by
    rw [← hg.1]
    exact mem_iUnion.mpr ⟨i,r,hr,rfl⟩
  have hp : 0 < s x := pos_of_mul_pos_right
    (((hs (1/4) ⟨by norm_num,le_rfl⟩).2 x ⟨hx.1.1,hv _ hx.1.1 hx.2.2⟩).1) (by norm_num)
  have he : w x ≤ C^2 * (f x^2 / s x) := by
    have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg hp.le (norm_nonneg _)) (hC x hx.1 hx.2.1 hx.2.2) 2) (sq_nonneg (f x))
    unfold w
    field_simp
    linarith only [hc]
  unfold fluxWeightedDensity
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← mul_assoc (C^2)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right he
    (mul_nonneg Metric.diam_nonneg (norm_nonneg _)))

/-- The jump in the first test is the angular trace of the two adjusted
radii. The remaining estimates are the bulk integration by parts and the
quantitative trace bound from the div-curl estimate. -/
theorem band_moment_test_scaled {F : E3 → E3 → ℝ} {l : ℝ} (hl₀ : 0 < l)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hreg : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ A : ℝ, 0 < A ∧ ∀ {φ : ℝ → ℝ} {η ξ H d k B m D C L C₀ C₁ : ℝ},
    ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
    (∀ x, 0 ≤ x → φ x = 1) → 0 < η → 0 < ξ → 0 < d → 0 ≤ B → 0 ≤ m →
    ∀ (t : ℝ) (N : Finset ℕ) (c : ℕ → E3) (τ : ℕ → ℝ)
      (S V K P : ℕ → Set E3) (R : ℕ → E3 → ℝ × ℝ → E3 × E3)
      (T₀ : ℕ → E3 → ℝ → ℝ) (f : ℕ → E3 → ℝ) (Y : ℕ → E3 → E3),
    (∀ n ∈ N, ‖c n‖ + |τ n| / 2 ≤ 1 / 2) →
    (∀ n ∈ N, embedded_surface (S n)) →
    (∀ n ∈ N, S n ∩ V n ⊆ closedBall (0:E3) (1/2)) →
    (∀ n ∈ N, FluxTurnSelection (S n) (V n) (K n) H d k (P n) (R n) (T₀ n)) →
    (∀ n ∈ N, LocallyLipschitzOn (S n) (f n)) →
    (∀ n ∈ N, ∀ x ∈ S n, f n x ≠ 0 → closedBall x (30*d) ⊆ V n) →
    let G := fun n (x : E3) => F (c n + τ n • x)
    let s := fun n => fluxRadius (S n) (P n) d k
    let a := fun n => fluxTraceSum (fluxContributing (S n) (P n) (V n) d k) (R n) (T₀ n)
    let T := ∑ n ∈ N, (a n (fun x => f n x^2 / s n x)).toReal
    let ψ := bandPsi φ η t
    let q := fun n => bandMomentJump (G n) (S n) (P n) d k ψ
    let J := fun n => a n (fun x => f n x^2 * ‖Y n x‖ * q n x)
    let W := fun n => a n (fun x => f n x^2 * s n x * ‖Y n x‖^2)
    let b := η * ((A*exp (η*A))^2 / (4*ξ))
    (∀ n ∈ N, ∃ M : ℝ, ∀ x ∈ fluxInterface (S n) (s n), ¬ fluxVertex (S n) (s n) x →
      f n x ≠ 0 → s n x * ‖Y n x‖ ≤ M) →
    (∑ n ∈ N, (W n).toReal) ≤ L*(B+η^2*m) + C₀ →
    b*L ≤ ξ/2 → b*C₀ + C₁ ≤ C →
    B ≤ √B*D + ξ/2*(B + η^2*m) + C₁ + (∑ n ∈ N, (J n).toReal) →
      (∀ n ∈ N, W n < ⊤ ∧ J n < ⊤) ∧ B ≤ √B*D + ξ*(B + η^2*m + η*T) + C := by
  obtain ⟨A,hA,hcorr⟩ := band_moment_arrival hl₀ hh hreg hell
  refine ⟨A,hA,?_⟩
  intro φ η ξ H d k B m D C L C₀ C₁ hc hmon hl hr hη hξ hd hB hm t N c τ S V K P R T₀ f Y
    hscale hs hv hsel hf hbuf G s a T ψ q J W b hY ht hsmall hC hbulk
  have hw (n) (hn : n ∈ N) :=
    band_moment_fan_weights hd (hsel n hn) (hf n hn) (hbuf n hn) (Y n) (hY n hn)
  let w := fun n x => f n x^2 * s n x * ‖Y n x‖^2
  have hw' (n) (hn : n ∈ N) := (hw n hn).1 (w n) (fun x _ hx => by simp [w,hx])
  choose! Z γ I hg using fun n (hn : n ∈ N) => (hw' n hn).1
  have hpt (n) (hn : n ∈ N) (x) (hx : x ∈ fluxInterface (S n) (s n))
      (hvx : ¬ fluxVertex (S n) (s n) x) (hfx : f n x ≠ 0) :=
    hcorr (c n) (τ n) (hscale n hn) (hs n hn) x hx
      (hv n hn ⟨hx.1,hbuf n hn x hx.1 hfx (mem_closedBall_self (by positivity))⟩) hvx
  choose! u v hu hv' huv he using hpt
  let j := fun n x => |ψ (s n x * exp (u n x)) - ψ (s n x * exp (v n x))| / ψ (s n x)
  let J₁ := fun n => ∑' i, ∫⁻ r in I n i, E (f n (γ n i r)^2 * ‖Y n (γ n i r)‖ *
    j n (γ n i r) * ‖deriv (γ n i) r‖)
  let W₁ := fun n => ∑' i, ∫⁻ r in I n i, fluxWeightedDensity (S n) (s n) (w n) (γ n i) r
  have hW (n) (hn : n ∈ N) : W₁ n = W n := (hw' n hn).2 (hg n hn)
  have hJ (n) (hn : n ∈ N) : J₁ n = J n := by
    have hu' := (hw n hn).1 (fun x => f n x^2 * ‖Y n x‖ * q n x) (fun x _ hx => by simp [hx])
    refine Eq.trans ?_ (hu'.2 (hg n hn))
    refine tsum_congr fun i => setLIntegral_congr_fun ((hg n hn).2.2 i).1 fun r hr' => ?_
    have hx : γ n i r ∈ {x ∈ fluxInterface (S n) (s n) | ¬ fluxVertex (S n) (s n) x ∧
        f n x ≠ 0} := by
      rw [← (hg n hn).1]
      exact mem_iUnion.mpr ⟨i,r,hr',rfl⟩
    have he' : q n (γ n i r) * Metric.diam (fluxIncoming (S n) (s n) (γ n i r)) =
        j n (γ n i r) := he n hn _ hx.1 hx.2.1 hx.2.2 ψ
    unfold fluxWeightedDensity
    rw [← he']
    simp only [mul_assoc,s]
  have hW' : (∑ n ∈ N, (W₁ n).toReal) ≤ L*(B+η^2*m) + C₀ := by
    exact (Finset.sum_congr rfl fun n hn => congrArg ENNReal.toReal (hW n hn)).trans_le ht
  have hJ' : (∑ n ∈ N, (J n).toReal) = ∑ n ∈ N, (J₁ n).toReal :=
    Finset.sum_congr rfl fun n hn => congrArg ENNReal.toReal (hJ n hn).symm
  rw [hJ'] at hbulk
  obtain ⟨hfin,hout⟩ := band_moment_test (A := A) hc hmon hl hr hη hξ hd hB hm t N
    S V K P R T₀ f u v Y Z γ I hsel hf hbuf hg
    (fun n hn x hx h₁ h₂ =>
      ⟨hu n hn x hx h₁ h₂,hv' n hn x hx h₁ h₂,huv n hn x hx h₁ h₂⟩)
    (fun n hn => (hW n hn).trans_lt (hw n hn).2) hW' hsmall hC hbulk
  exact ⟨fun n hn => ⟨(hw n hn).2,(hJ n hn).symm.trans_lt (hfin n hn)⟩,hout⟩

end RemovableSingularityLean.Weights
