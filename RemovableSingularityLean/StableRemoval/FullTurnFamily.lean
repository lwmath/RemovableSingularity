/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnRate
public import RemovableSingularityLean.StableRemoval.FullTurnFrame
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Ring

/-!
# The angular conclusions under the fixed-radius mass limit

§7, conditional on §7 at twice one fixed radius.
The index filter can encode the limit θ ↓ 0 and the choices of the
test functions. The selected frame can be any of the measurable
oriented frames supplied by the radial construction.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped Real RealInnerProductSpace ContDiff

local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "U" => ball (0 : E3) 1

private theorem full_turn_drop_speed {ι : Type*} {p : Filter ι} {θ I J : ι → ℝ} {a : ℝ}
    (ht : Tendsto θ p (𝓝 0)) (h : ∀ᶠ i in p,
      0 < θ i ∧ |I i - J i| ≤ a * θ i * Real.sqrt (θ i))
    (hJ : Tendsto (fun i => J i / θ i) p (𝓝 0)) :
    Tendsto (fun i => I i / θ i) p (𝓝 0) := by
  have hd : Tendsto (fun i => (I i - J i) / θ i) p (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hlim := ht.sqrt.const_mul a
    rw [Real.sqrt_zero,mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [h] with i hi
    change |(I i - J i) / θ i| ≤ a * Real.sqrt (θ i)
    rw [abs_div,abs_of_pos hi.1,div_le_iff₀ hi.1]
    exact hi.2.trans_eq (mul_right_comm _ _ _)
  have he := hd.add hJ
  simpa only [sub_div,sub_add_cancel,add_zero] using he

/-- Fixed small-radius mass tending to zero suffices for both angular
integrals and the tilt bound. The energy uses the original scale. -/
theorem full_turn_family {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {ι : Type*} {p : Filter ι} {θ : ι → ℝ} {f : ι → E3 → ℝ}
    {S : Set E3} {N v : E3 → E3} {β : E3 → Cov} {A B : ℝ}
    (hs : embedded_surface S) (hp : proper_in S (U \ {0})) (hstat : stationary F S (U \ {0}))
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hv : AEStronglyMeasurable v ((μ).restrict S))
    (ht : ∀ x ∈ S, ‖v x‖ = 1 ∧ ⟪N x,v x⟫ = 0)
    (hγ : ∀ x ∈ S, Real.sqrt (1 - (⟪x,N x⟫/‖x‖)^2) • (‖x‖ • v x) = tubeCross (N x) x)
    (hB : 0 ≤ B) (hβ : ContinuousOn β (sphere 0 1))
    (hb : ∀ n : E3, ‖n‖ = 1 → ‖β n‖ ≤ B)
    (hlipβ : ∀ n n' : E3, ‖n‖ = 1 → ‖n'‖ = 1 → ‖β n - β n'‖ ≤ B * ‖n - n'‖)
    (hθ : Tendsto θ p (𝓝 0))
    (hfamily : ∀ᶠ i in p, 0 < θ i ∧
      (∃ J, LipschitzOnWith J (f i) S) ∧ HasCompactSupport (S.domRestrict (f i)) ∧
      (∀ y ∈ closure {x ∈ S | f i x ≠ 0}, y ∈ S ∧ ‖y‖ < min (1/8) (L/L⁻¹)) ∧
      (∫ x in S, f i x^2 ∂μ) = 1 ∧
      (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S (f i) x‖^2 +
        f i x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * (θ i)^2)
    (hfixed : ∃ l ∈ Ioc (0:ℝ) 1, Tendsto (fun i =>
      ∫ x in {x ∈ S | relativeCurvatureRadius S x < 2*l}, f i x^2 ∂μ) p (𝓝 0)) :
    let γ := fun x => Real.sqrt (1 - (⟪x,N x⟫ / ‖x‖)^2)
    let I := fun i x => f i x^2 * β (N x) (‖x‖ • svShape S N x (v x))
    let J := fun i x => γ x * I i x
    (∀ᶠ i in p, IntegrableOn (I i) S μ ∧ IntegrableOn (J i) S μ ∧
      (∫ x in S, f i x^2 * (⟪x,N x⟫/‖x‖)^2 ∂μ) ≤ (1+A)*θ i) ∧
      Tendsto (fun i => (∫ x in S, J i x ∂μ) / θ i) p (𝓝 0) ∧
      Tendsto (fun i => (∫ x in S, I i x ∂μ) / θ i) p (𝓝 0) := by
  intro γ I J
  obtain ⟨l,hl,hm⟩ := hfixed
  obtain ⟨b,C,Q,_,_,_,hc'⟩ := full_turn_band hL hL' hh hf hell
  obtain ⟨n,hbound⟩ := hc' l hl
  have hJ : Tendsto (fun i => (∫ x in S, J i x ∂μ) / θ i) p (𝓝 0) := by
    apply full_turn_rate_limit (L := L) (l := l) (b := b) (C := C) (Q := Q)
      (B := B) (n := n) (A := A) hθ hm
    filter_upwards [hfamily] with i hi
    obtain ⟨hi',hlip,hsup,hsmall,hmass,hE⟩ := hi
    refine ⟨hi',?_⟩
    intro α τ hα hτ
    have heq : (∫ x in S, J i x ∂μ) =
        ∫ x in S, f i x^2 * β (N x) (svShape S N x (tubeCross (N x) x)) ∂μ := by
      refine setIntegral_congr_fun (measurableSet_gap_surface hs) ?_
      intro x hx
      simp only [J,I,γ,← hγ x hx,map_smul,smul_eq_mul]
      ring
    rw [heq]
    exact hbound hs hp hstat hlip hsup hsmall hc hn hα hτ hB hβ hb hlipβ hmass.le hE le_rfl
  have h₀ : (0:E3) ∉ U \ {0} := fun h => h.2 rfl
  have ho : IsOpen (U \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hu : ∀ᶠ i in p, θ i ≤ 1 := (hθ.eventually (gt_mem_nhds zero_lt_one)).mono
    (fun _ h => h.le)
  refine ⟨?_,hJ,full_turn_drop_speed (a := B*(1+2*A)/2) hθ ?_ hJ⟩
  · filter_upwards [hfamily,hu] with i hi hi'
    obtain ⟨hi'',hlip,hsup,_,hmass,hE⟩ := hi
    obtain ⟨hI,hJ',_⟩ := full_turn_gamma hs hp ho h₀ hc hn hlip hsup hi'' hi'
      hmass hE hv ht hβ hB hb
    exact ⟨hI,hJ',full_turn_tilt_normalized hs hp ho h₀ hc hn hlip hsup hi'' hi' hmass hE⟩
  filter_upwards [hfamily,hu] with i hi hi'
  obtain ⟨hi'',hlip,hsup,_,hmass,hE⟩ := hi
  exact ⟨hi'',(full_turn_gamma hs hp ho h₀ hc hn hlip hsup hi'' hi' hmass hE hv ht
    hβ hB hb).2.2.2⟩

end RemovableSingularityLean.StableRemoval
