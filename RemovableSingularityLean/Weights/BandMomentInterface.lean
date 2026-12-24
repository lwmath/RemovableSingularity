/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentFlux
import RemovableSingularityLean.OneSidedCurvature.HigherAbsorb
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The discontinuous factor in the first test

§7. Use the same regular arcs as the flux inequality.
Here u and v are the two logarithmic corrections to the radius at
the arrivals. Only the jump mass needs to be measurable for the
integral splitting. The field trace can be bounded on these arcs
without an invariance assumption for its integral.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set MeasureTheory IntrinsicFlux OneSidedCurvature
open scoped ENNReal ContDiff

local notation "E" => ENNReal.ofReal

variable {φ : ℝ → ℝ} {η A ξ : ℝ}

private theorem band_moment_jump_young (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ)
    (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    (hη : 0 < η) (hξ : 0 < ξ) {u v s z d : ℝ} (hs : 0 < s) (hz : 0 ≤ z)
    (hd : 0 ≤ d) (hu : |u| ≤ A) (hv : |v| ≤ A) (h : |u - v| ≤ A*d)
    (t f a : ℝ) (ha : 0 ≤ a) :
    let ψ := bandPsi φ η t
    f^2 * z * (|ψ (s*exp u) - ψ (s*exp v)| / ψ s) * a ≤
      η * ((A*exp (η*A))^2 / (4*ξ)) * (f^2 * s * z^2 * (d*a)) +
      η * ξ * (f^2 / s * (d*a)) := by
  intro ψ
  have hp : 0 < ψ s := exp_pos _
  have hb : |ψ (s*exp u) - ψ (s*exp v)| ≤ η * |u-v| * (exp (η*A) * ψ s) := by
    have hu' : |log (s*exp u) - log s| ≤ A := by
      rwa [log_mul hs.ne' (exp_pos _).ne',log_exp,add_sub_cancel_left]
    have hv' : |log (s*exp v) - log s| ≤ A := by
      rwa [log_mul hs.ne' (exp_pos _).ne',log_exp,add_sub_cancel_left]
    have hj := band_moment_profile_jump hc hmon hl hr hη hs
      (mul_pos hs (exp_pos u)) (mul_pos hs (exp_pos v)) hu' hv' t
    rw [log_mul hs.ne' (exp_pos _).ne',log_mul hs.ne' (exp_pos _).ne',
      log_exp,log_exp,add_sub_add_left_eq_sub] at hj
    exact hj
  let L := A*exp (η*A)
  have he : |ψ (s*exp u) - ψ (s*exp v)| / ψ s ≤ η * L * d := by
    apply (div_le_iff₀ hp).mpr
    exact (hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hη.le)
      (mul_pos (exp_pos _) hp).le)).trans_eq (by unfold L; ring)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (mul_nonneg (sq_nonneg f) hz)) ha).trans ?_
  have hy := mul_nonneg (mul_nonneg (sq_nonneg f) (mul_nonneg hd ha))
    (sq_nonneg (L*z*s - 2*ξ))
  change f^2 * z * (η*L*d) * a ≤ η * (L^2 / (4*ξ)) * (f^2*s*z^2*(d*a)) +
    η*ξ * (f^2/s*(d*a))
  field_simp
  linarith only [hy]

theorem band_moment_interface (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ)
    (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    (hη : 0 < η) (hξ : 0 < ξ) {S : Set E3} {s f : E3 → ℝ} {T : ℝ≥0∞}
    (hf : ContinuousOn f S) (ht : FluxWeightedTrace S s f (fun x => f x^2 / s x) T)
    {ι : Type} [Countable ι] {γ : ι → ℝ → E3} {I : ι → Set ℝ}
    (hg : FluxTraceArcs S s f γ I)
    (hm : ∀ i, Measurable ((I i).domRestrict (fun r => Metric.diam (fluxIncoming S s (γ i r)))))
    (u v : E3 → ℝ) (Y : E3 → E3) (t : ℝ)
    (h : ∀ x ∈ fluxInterface S s, ¬ fluxVertex S s x → f x ≠ 0 →
      0 < s x ∧ |u x| ≤ A ∧ |v x| ≤ A ∧
        |u x - v x| ≤ A * Metric.diam (fluxIncoming S s x)) :
    let ψ := bandPsi φ η t
    let j := fun x => |ψ (s x * exp (u x)) - ψ (s x * exp (v x))| / ψ (s x)
    let w := fun x => f x^2 * s x * ‖Y x‖^2
    (∑' i, ∫⁻ r in I i, E (f (γ i r)^2 * ‖Y (γ i r)‖ * j (γ i r) * ‖deriv (γ i) r‖)) ≤
      E (η * ((A*exp (η*A))^2 / (4*ξ))) *
        (∑' i, ∫⁻ r in I i, fluxWeightedDensity S s w (γ i) r) + E (η*ξ) * T := by
  intro ψ j w
  rw [← ht.2 hg,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add]
  refine tsum_le_tsum fun i => ?_
  have hx (r) (hr : r ∈ I i) :
      γ i r ∈ {x ∈ fluxInterface S s | ¬ fluxVertex S s x ∧ f x ≠ 0} := by
    rw [← hg.1]
    exact mem_iUnion.mpr ⟨i,r,hr,rfl⟩
  obtain ⟨hi,_,_,hd⟩ := hg.2.2 i
  have hγ : ContinuousOn (γ i) (I i) := fun r hr => (hd r hr).1.continuousAt.continuousWithinAt
  have hs : ContinuousOn (s ∘ γ i) (I i) :=
    fun r hr => (hd r hr).2.2.1.continuousAt.continuousWithinAt
  unfold fluxWeightedDensity
  rw [← one_mul (∫⁻ r in I i, _),← ENNReal.ofReal_one]
  refine higher_lintegral_split hi zero_le_one (by positivity) (by positivity) ?_ ?_
  · apply aemeasurable_restrict_of_measurable_subtype hi
    have h₁ := (continuousOn_iff_continuous_domRestrict.mp
      (hf.comp hγ fun r hr => (hx r hr).1.1)).measurable
    have h₂ := (continuousOn_iff_continuous_domRestrict.mp hs).measurable
    exact ((h₁.pow_const 2).div h₂).mul
      ((hm i).mul ((measurable_deriv (γ i)).norm.comp measurable_subtype_coe))
  intro r hr'
  obtain ⟨hs',hu,hv,hd'⟩ := h _ (hx r hr').1 (hx r hr').2.1 (hx r hr').2.2
  rw [one_mul]
  exact band_moment_jump_young hc hmon hl hr hη hξ hs' (norm_nonneg _)
    Metric.diam_nonneg hu hv hd' t _ _ (norm_nonneg _)

/-- On the selected fans the same test and buffer as in the paired
flux inequalities supply both the measurable jump and its finite mass.
Pass to real integrals only after bounding the field trace. -/
theorem band_moment_interface_real (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ)
    (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    (hη : 0 < η) (hξ : 0 < ξ) {S V K P : Set E3} {H d k : ℝ} (hd : 0 < d)
    {R : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
    (hsel : FluxTurnSelection S V K H d k P R T)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → Metric.closedBall x (30*d) ⊆ V) :
    let s := fluxRadius S P d k
    let T₀ := fluxTraceSum (fluxContributing S P V d k) R T (fun x => f x^2 / s x)
    ∀ {ι : Type} [Countable ι] {γ : ι → ℝ → E3} {I : ι → Set ℝ},
    FluxTraceArcs S s f γ I →
    ∀ (u v : E3 → ℝ) (Y : E3 → E3) (t : ℝ),
    (∀ x ∈ fluxInterface S s, ¬ fluxVertex S s x → f x ≠ 0 →
      |u x| ≤ A ∧ |v x| ≤ A ∧ |u x - v x| ≤ A * Metric.diam (fluxIncoming S s x)) →
    let ψ := bandPsi φ η t
    let j := fun x => |ψ (s x * exp (u x)) - ψ (s x * exp (v x))| / ψ (s x)
    let w := fun x => f x^2 * s x * ‖Y x‖^2
    let J := ∑' i, ∫⁻ r in I i, E (f (γ i r)^2 * ‖Y (γ i r)‖ * j (γ i r) * ‖deriv (γ i) r‖)
    let D := ∑' i, ∫⁻ r in I i, fluxWeightedDensity S s w (γ i) r
    D < ⊤ → J < ⊤ ∧ J.toReal ≤ η * ((A*exp (η*A))^2 / (4*ξ)) * D.toReal + η*ξ*T₀.toReal := by
  intro s T₀ ι _ γ I hg u v Y t h ψ j w J D hD
  obtain ⟨_,_,_,_,_,_,_,_,_,hs,_,_,_,_,_,_,_,_,ht⟩ := hsel
  have hb (x) (hx : x ∈ S) (hn : f x ≠ 0) : Metric.closedBall x (13/4*d) ⊆ V :=
    (Metric.closedBall_subset_closedBall (by linarith only [hd])).trans (hbuf x hx hn)
  obtain ⟨hw,hT,_,hm,_⟩ := (ht hf hb).1
  have hu (x) (hx : x ∈ fluxInterface S s) (hv : ¬ fluxVertex S s x) (hn : f x ≠ 0) :
      0 < s x ∧ |u x| ≤ A ∧ |v x| ≤ A ∧ |u x - v x| ≤ A * Metric.diam (fluxIncoming S s x) := by
    have hxv := hbuf x hx.1 hn (Metric.mem_closedBall_self (by positivity))
    have hpos := ((hs (1/4) ⟨by norm_num,le_rfl⟩).2 x ⟨hx.1,hxv⟩).1
    exact ⟨pos_of_mul_pos_right hpos (by norm_num),h x hx hv hn⟩
  have hj := band_moment_interface hc hmon hl hr hη hξ hf.continuousOn hw hg (hm hg) u v Y t hu
  have h₁ := ENNReal.mul_lt_top (a := E (η * ((A*exp (η*A))^2 / (4*ξ)))) ENNReal.ofReal_lt_top hD
  have h₂ := ENNReal.mul_lt_top (a := E (η*ξ)) ENNReal.ofReal_lt_top hT
  have h₃ := ENNReal.add_lt_top.mpr ⟨h₁,h₂⟩
  refine ⟨hj.trans_lt h₃,(ENNReal.toReal_mono h₃.ne hj).trans_eq ?_⟩
  rw [ENNReal.toReal_add h₁.ne h₂.ne,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]

end RemovableSingularityLean.Weights
