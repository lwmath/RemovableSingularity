/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandStepCosts
public import RemovableSingularityLean.Weights.BandLossZero
public import RemovableSingularityLean.Weights.BandInitialPsi
public import RemovableSingularityLean.Weights.BandIterate
import Mathlib.Tactic.Linarith

/-!
# Control through an arbitrary prefix of the actual counts

§6. Use the original initial moment at zero. At each
successor take the discarded mass and cumulative comparison from
the preceding conclusion. The current interior moment is never
used to estimate its own normalizer.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory RemovalCriteria
open scoped RealInnerProductSpace ContDiff
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {W V : E3 → ℝ} {k φ : ℝ → ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {M η ε B C K D H τ J c α : ℝ}

theorem band_prefix_costs (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ → bandNeighbors S →
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ,
    ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
    (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
    ∀ {J α c : ℝ}, 0 < J → 0 < α → α ≤ 1 → 0 ≤ c → c < 1 →
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
    (∀ x, 0 ≤ x → φ x = 1) → ∀ {η : ℝ}, 0 < η →
    ∀ {τ : ℝ}, 0 < τ → 3 * τ ≤ 1 / 2 →
    ∀ {H ε η₀ C₀ : ℝ}, 2 ≤ H → 40 * δ 1 ≤ ε → 0 < η₀ → 0 ≤ C₀ →
    η ≤ η₀ → C₀ ≤ K → c < (1/1000) * η / 8 →
    ∀ᶠ M : ℝ in atTop,
      let W := bandIterate S α ε M δ k J c
      let W₀ := initialWeight S α ε M
      (∀ x ∈ S, 0 < W₀ x) →
      IntegrableOn (fun x => W₀ x * relativeCurvatureRadius S x ^ (-(2 + η₀)))
        (S ∩ initialBand M 0) radialMeasure →
      (∀ U : Set E3, MeasurableSet U → U ⊆ initialBand M 0 →
        (∀ x ∈ U, M / 4 ≤ |logRadius x - M|) →
        (∫ x in S ∩ U, W₀ x * relativeCurvatureRadius S x ^ (-(2 + η₀)) ∂radialMeasure) ≤
          C₀ * exp (-ε*M/5)) →
      (∫ x in S ∩ initialBand M 0, W₀ x * relativeCurvatureRadius S x ^ (-(2 + η₀))
        ∂radialMeasure) ≤ C₀ →
      (∀ i ≤ N, IntegrableOn (W i) (countCore S M δ i) radialMeasure ∧
        (∫ x in countCore S M δ i, W i x ∂radialMeasure) = 1 ∧
        (∀ x ∈ countDomain S M δ i, 0 < W i x) ∧
        bandRegular E3 S (countDomain S M δ i) (W i)) →
      ∀ i < N, (∀ l ≤ i, ∀ x ∈ countDomain S M δ l,
        relativeCurvatureRadius S x * ‖bandZ S (W l) (bandExponent α c l) x‖ ≤ B) →
      (∀ l ≤ i, 0 < l →
        IntegrableOn (bandMomentDensity S (W l) φ η M δ l) (countInterior S M δ l) radialMeasure ∧
        (∫ x in countInterior S M δ l, bandMomentDensity S (W l) φ η M δ l x ∂radialMeasure) ≤ K) →
      bandStepCosts S M δ i W₀ (W i) k α J c φ η C H τ := by
  obtain ⟨C,hC,hq⟩ := band_step_costs hB hK
  refine ⟨C,hC,?_⟩
  intro S hs hp h δ hd hstep N k hk hsupp hn hone he J α c hJ ha ha' hc hu φ hf hmon hl hr η hη
    τ hτ hτ' H ε η₀ C₀ hH hsmall hη₀ hC₀ hη' hK' hc'
  have hε : 0 < ε := by linarith only [hsmall,hd 1]
  filter_upwards [hq hs hp h hd hstep N hk hsupp hn hone he hJ ha ha' hc hu hf hmon hl hr hη hτ hτ'
    hH hsmall hη₀ hC₀ hc',eventually_ge_atTop (400:ℝ),
    (band_base_error hε (hd 1) C₀).1.eventually (gt_mem_nhds hτ)] with M hpass hM herr
  intro W W₀ hw₀ hinit htail hbase hall i hi hZ hprev
  induction i with
  | zero =>
    have hMeas : Measurable W₀ := by
      have hlog : Measurable logRadius := measurable_norm.log.neg
      unfold W₀ initialWeight initialProfile
      fun_prop
    obtain ⟨hg,hg'⟩ := band_initial_psi hs hp hf hmon hl hr hη hη'
      (mul_nonneg (hd 1).le (show 0 ≤ M by linarith only [hM])) hw₀ hMeas hinit hbase
    obtain ⟨hi₀,hunit,hw,hreg⟩ := hall 0 hi.le
    have hloss := band_loss_zero hs hp hM hτ.le
      ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hC₀)).trans (le_of_lt herr))
      hη₀ hw₀ hi₀ hinit htail
    obtain ⟨hi₁,_,_,hreg₁⟩ := hall 1 hi
    refine hpass 0 (Finset.mem_range.mpr hi) W₀ hw₀ hinit htail (W 0) hw hreg
      (hZ 0 le_rfl) hg (hg'.trans hK') hi₀ hunit hloss ?_ hreg₁ hi₁
    intro x hx
    simp [W,W₀,bandIterate]
  | succ i ih =>
    have hh := ih (Nat.lt_of_succ_lt hi) (fun l hl => hZ l (Nat.le_succ_of_le hl))
      (fun l hl => hprev l (Nat.le_succ_of_le hl))
    obtain ⟨_,_,_,_,hampl,hloss,_⟩ := hh
    obtain ⟨hg,hg'⟩ := hprev (i+1) le_rfl (Nat.succ_pos _)
    obtain ⟨hi₀,hunit,hw,hreg⟩ := hall (i+1) hi.le
    obtain ⟨hi₁,_,_,hreg₁⟩ := hall (i+2) hi
    exact hpass (i+1) (Finset.mem_range.mpr hi) W₀ hw₀ hinit htail (W (i+1)) hw hreg
      (hZ _ le_rfl) hg hg' hi₀ hunit hloss (fun x hx => (hampl x hx).2) hreg₁ hi₁

end RemovableSingularityLean.Weights
