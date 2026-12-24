/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngleWithin
public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalDirection
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Ring

/-!
# Changing variables on a single side of an interface arc

§5. On an injective piece, the angle is
injective because the center and angle already determine the terminal
point. Apply one-dimensional substitution to the actual angular
weight. The opposite parameter may use another angle at the same center.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory

/-- Terminal angular density with the same scalar weight on both sides. -/
@[expose] noncomputable def fluxScalarWeight (w : E3 → ℝ) (X : Q → E3) (z : Q) : ℝ≥0∞ :=
  E (w (X z) * ‖fderiv ℝ X z (0,1)‖)

theorem flux_angle_substitution {S : Set E3} {s : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {J : Set (E3 × ℝ)} {p : E3} {I : Set ℝ}
    {G : E3 × ℝ → E3 → Q} {γ : ℝ → E3} {α : ℝ → ℝ} {r : ℝ → E3 × ℝ} {l : ℝ}
    (hi : InjOn (fluxEndpoint A T) J)
    (hc : ∀ q ∈ J, FluxAngleChart S s (A q.1) (T q.1 q.2,q.2) (G q))
    (hI : MeasurableSet I) (hγ : InjOn γ I) (hα : ContinuousOn α I)
    (hg : ∀ t ∈ I, DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧
      DifferentiableAt ℝ (s ∘ γ) t ∧ ∀ᶠ u in 𝓝 t, γ u ∈ S) :
    let Y := fluxEndpoint A T
    let X := fun z => (A p z).1
    let q := fun t => (p,α t)
    (∀ t ∈ I, q t ∈ J ∧ r t ∈ J ∧ q t ≠ r t ∧ (Y (q t)).1 = γ t ∧
      (Y (r t)).1 = γ t ∧ s (γ t) = l + T p (α t)) →
    ∀ f : E3 → ℝ,
      (∫⁻ θ in α '' I, fluxScalarWeight f X (T p θ,θ)) =
        ∫⁻ t in I, E (f (γ t) *
          (‖(Y (q t)).2 - (Y (r t)).2‖ / 2 * ‖deriv γ t‖)) := by
  intro Y X q h f
  let g := fun t => deriv (fun u => (G (q t) (γ u)).2) t
  have ha (t) (ht : t ∈ I) : (A p (T p (α t),α t)).1 = γ t ∧ s (γ t) = l + T p (α t) :=
    ⟨(h t ht).2.2.2.1,(h t ht).2.2.2.2.2⟩
  have hd (t) (ht : t ∈ I) : HasDerivWithinAt α (g t) I t := by
    obtain ⟨hd,_,hs,_⟩ := hg t ht
    exact flux_angle_within ht (hα t ht) hd hs.continuousAt ha (hc (q t) (h t ht).1)
  have hj : InjOn α I := by
    intro t ht u hu he
    apply hγ ht hu
    rw [← (ha t ht).1,← (ha u hu).1,he]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hI hd hj]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hI] with t ht
  obtain ⟨hq,hr,hne,hx,hy,_⟩ := h t ht
  obtain ⟨hd,hn,hs,hm⟩ := hg t ht
  have he : |g t| * ‖fderiv ℝ X (T p (α t),α t) (0,1)‖ =
      ‖(Y (q t)).2 - (Y (r t)).2‖ / 2 * ‖deriv γ t‖ :=
    (flux_angle_pair hi hc hq hr hne (hx.trans hy.symm) hx.symm hd hn hs hm).2
  have hx' : X (T p (α t),α t) = γ t := hx
  unfold fluxScalarWeight
  rw [hx',← he,← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

end RemovableSingularityLean.IntrinsicFlux
