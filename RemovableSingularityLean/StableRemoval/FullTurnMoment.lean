/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnFamily
public import RemovableSingularityLean.StableRemoval.FullTurnFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The full turn estimates from the higher moment

§7. Apply the fixed-radius
limit at twice one sufficiently small relative radius. Both
angular conclusions use the same test and tangent frame.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ

/-- Both angular limits and the tilt estimate under the higher
moment, normalization and small energy assumptions. -/
theorem full_turn_moment {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {ι : Type*} {p : Filter ι} {θ : ι → ℝ} {f : ι → E3 → ℝ}
    {S : Set E3} {N v : E3 → E3} {β : E3 → Cov} {A B C η : ℝ}
    (hs : embedded_surface S) (hp : proper_in S (U \ {0})) (hstat : stationary F S (U \ {0}))
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hv : AEStronglyMeasurable v ((μ).restrict S))
    (ht : ∀ x ∈ S, ‖v x‖ = 1 ∧ ⟪N x,v x⟫ = 0)
    (hγ : ∀ x ∈ S, Real.sqrt (1 - (⟪x,N x⟫/‖x‖)^2) • (‖x‖ • v x) = tubeCross (N x) x)
    (hB : 0 ≤ B) (hβ : ContinuousOn β (sphere 0 1))
    (hb : ∀ n : E3, ‖n‖ = 1 → ‖β n‖ ≤ B)
    (hlipβ : ∀ n n' : E3, ‖n‖ = 1 → ‖n'‖ = 1 → ‖β n - β n'‖ ≤ B * ‖n - n'‖)
    (hη : 0 < η) (hθ : Tendsto θ p (𝓝 0))
    (hfamily : ∀ᶠ i in p, 0 < θ i ∧
      (∃ J, LipschitzOnWith J (f i) S) ∧ HasCompactSupport (S.domRestrict (f i)) ∧
      (∀ y ∈ closure {x ∈ S | f i x ≠ 0}, y ∈ S ∧ ‖y‖ < min (1/8) (L/L⁻¹)) ∧
      (∫ x in S, f i x^2 ∂μ) = 1 ∧
      (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S (f i) x‖^2 +
        f i x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * (θ i)^2)
    (hmoment : ∀ᶠ i in p,
      (∫ x in S, f i x^2 * relativeCurvatureRadius S x ^ (-(2+η)) ∂μ) ≤ C) :
    let γ := fun x => Real.sqrt (1 - (⟪x,N x⟫ / ‖x‖)^2)
    let I := fun i x => f i x^2 * β (N x) (‖x‖ • svShape S N x (v x))
    let J := fun i x => γ x * I i x
    (∀ᶠ i in p, IntegrableOn (I i) S μ ∧ IntegrableOn (J i) S μ ∧
      (∫ x in S, f i x^2 * (⟪x,N x⟫/‖x‖)^2 ∂μ) ≤ (1+A)*θ i) ∧
      Tendsto (fun i => (∫ x in S, J i x ∂μ) / θ i) p (𝓝 0) ∧
      Tendsto (fun i => (∫ x in S, I i x ∂μ) / θ i) p (𝓝 0) := by
  obtain ⟨τ,hτ,hfixed⟩ := full_turn_fixed hL (F := F)
    (fun y hy n hn => (hell y hy n hn).1.1) (fun y _ => hh y) hf
    (fun y hy n hn => (hell y hy n hn).2.2)
  apply full_turn_family hL hL' hh hf hell hs hp hstat hc hn hv ht hγ hB hβ hb hlipβ
    hθ hfamily
  refine ⟨τ/2,⟨half_pos hτ.1,by linarith only [hτ.2]⟩,?_⟩
  rw [show 2*(τ/2) = τ by ring]
  refine hfixed (A := A) (C := C) hs hp hstat hη.le hθ ?_ τ ⟨hτ.1,le_rfl⟩
  filter_upwards [hfamily,hmoment] with i hi hi'
  obtain ⟨hi'',hlip,hsup,hsmall,_,hE⟩ := hi
  refine ⟨hi'',hlip,hsup,?_,hE,hi'⟩
  exact fun y hy hf' => (lt_min_iff.mp (hsmall y (subset_closure ⟨hy,hf'⟩)).2).1

end RemovableSingularityLean.StableRemoval
