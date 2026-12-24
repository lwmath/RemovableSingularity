/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnExchange
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Positive and negative terminal traces

§5. Compare one signed trace with the negative of
the opposite trace plus the mixed jump weight. The actual angular
integrands supply measurability on each side.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

local notation "Q" => ℝ × ℝ
local notation "R" => cappedRadius
local notation "D" => intrinsicEDist

theorem flux_label_parts {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    {C : ℝ} (hC : 0 ≤ C) (u : E3 × ℝ → ℝ) :
    let Z := fluxContributing S P V d k
    let J := Z ×ˢ Ioc (-π) π
    let Y := fluxEndpoint A T
    let s := fluxRadius S P d k
    let w := fun x => f x ^ 2 * gapBaseCurvature S x
    ∀ g : Z → ℝ → ℝ,
    (∀ p, IntervalIntegrable (g p) volume (-π) π) →
    (∀ p, ∀ᵐ θ ∂volume.restrict (Ioc (-π) π),
      g p θ = u (p,θ) * fluxPolarDensity (A p) (T p θ,θ)) →
    (∀ q ∈ J, f (Y q).1 = 0 → u q = 0) →
    (∀ q ∈ J, ∀ r ∈ J, q ≠ r → (Y q).1 = (Y r).1 →
      ¬ fluxVertex S s (Y q).1 → f (Y q).1 ≠ 0 → |u q + u r| ≤ C * w (Y q).1) →
    ∀ a : ℝ, a = 1 ∨ a = -1 →
      (∑' p : Z, ∫⁻ θ in Ioc (-π) π, E (a * g p θ)) ≤
      (∑' p : Z, ∫⁻ θ in Ioc (-π) π, E (-(a * g p θ))) + E C * fluxTraceSum Z A T w := by
  intro Z J Y s w g hg he hz hp a ha
  let v := fun q => -(a * u q) + C * w (Y q).1
  have h := flux_turn_exchange hs hd hk hsel hf hbuf (fun q => a * u q) v (by
    intro q hq h0
    change f (Y q).1 = 0 at h0
    simp [v,w,hz q hq h0,h0]) (by
    intro q hq r hr hne heq hn h0
    have hu := hp q hq r hr hne heq hn h0
    change a * u q ≤ -(a * u r) + C * w (Y r).1
    rw [← heq]
    rcases ha with ha | ha <;> rw [ha] <;> linarith only [abs_le.mp hu])
  refine le_trans (le_trans (le_of_eq ?_) h) ?_
  · apply tsum_congr
    intro p
    apply lintegral_congr_ae
    filter_upwards [he p] with θ hθ
    rw [hθ,← mul_assoc]
    rfl
  unfold fluxTraceSum
  rw [← ENNReal.tsum_mul_left,← tsum_add]
  refine tsum_le_tsum fun p => ?_
  let k := fun θ => E (-(a * g p θ))
  let b := fun θ => fluxScalarWeight w (fun z => (A p z).1) (T p θ,θ)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    ((neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos).le).mp (hg p)
  have hm : AEMeasurable k (volume.restrict (Ioc (-π) π)) :=
    (hi.const_mul a).neg.aemeasurable.ennreal_ofReal
  change (∫⁻ θ in Ioc (-π) π, fluxLabelWeight A T v p θ) ≤
    (∫⁻ θ in Ioc (-π) π, k θ) + E C * ∫⁻ θ in Ioc (-π) π, b θ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left' hm]
  apply lintegral_mono_ae
  filter_upwards [he p] with θ hθ
  unfold fluxLabelWeight v k
  rw [add_mul,neg_mul,mul_assoc,mul_assoc,← hθ]
  exact ENNReal.ofReal_add_le.trans (le_of_eq (congrArg (_ + ·) (ENNReal.ofReal_mul hC)))


end RemovableSingularityLean.IntrinsicFlux
