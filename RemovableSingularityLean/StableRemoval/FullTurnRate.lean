/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The angular error divided by the energy scale

Choose α = √θ and τ = θ/σ. First let θ and the mass at twice the
fixed radius tend to zero. Then let σ tend to zero. No rate of
convergence for the small-radius mass is needed.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Filter Topology
open scoped Real

local notation "T" => (2 * π)

private noncomputable def fullTurnScale (B H A D P σ t m J : ℝ) : ℝ :=
  B*((A+P+D+D)*t) + B*(σ*A + σ⁻¹*(2*(m+D*t^2))) +
    B*(96*((D+P)*t) + H*((D+1)*Real.sqrt t) + 216*(σ*D+σ⁻¹*J)) / T

private theorem full_turn_scale (B H A D P σ t m J : ℝ) (ht : 0 < t) :
    B * (A*t^2 + P*t^2 + D*t^2 + D*t^2) +
      B * ((t/σ)⁻¹*(A*t^2) + t/σ*(2*(m+D*t^2))) +
      B * (96*(D*t^2 + P*t^2) + H*((Real.sqrt t)⁻¹*(D*t^2) + (Real.sqrt t)^3) +
        216*((t/σ)⁻¹*(D*t^2) + t/σ*J)) / T =
      t * fullTurnScale B H A D P σ t m J := by
  have h (a : ℝ) : (t/σ)⁻¹ * (a*t^2) = t * (σ*a) := by
    rw [inv_div]
    field_simp
  have hs : (Real.sqrt t)⁻¹*(D*t^2) + (Real.sqrt t)^3 = t*((D+1)*Real.sqrt t) := by
    have hu : (Real.sqrt t)⁻¹ * t = Real.sqrt t := by
      apply (mul_left_cancel₀ (Real.sqrt_pos.mpr ht).ne')
      rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr ht).ne',← pow_two,Real.sq_sqrt ht.le]
    calc
      _ = ((Real.sqrt t)⁻¹*t)*(D*t) + (Real.sqrt t)^2*Real.sqrt t := by ring
      _ = _ := by rw [hu,Real.sq_sqrt ht.le]; ring
  rw [h A,h D,hs]
  unfold fullTurnScale
  ring

private noncomputable def fullTurnRate (L l b C Q B n A σ t M : ℝ) : ℝ :=
  let D := 2*T^2*A
  let m := ((b*l/128)^2)⁻¹ * (D*t^2) + n * (2*(M + D*t^2))
  let P := 2*(A + (l⁻¹)^2*D)
  let H := 2*C*(96/(l/2))*Real.sqrt (96/(l/2))
  let J := Q*(2*(A*t^2) + 16*(L⁻¹)^2/L^2*(A*t^2) + 2*(80/fullTurnWidth l b)^2*m)
  fullTurnScale B H A D P σ t m J

private theorem full_turn_rate (L l b C Q B n A σ t M : ℝ) (ht : 0 < t) :
    fullTurnAngularBound L l b C Q B n M (A*t^2) (Real.sqrt t) (t/σ) =
      t * fullTurnRate L l b C Q B n A σ t M := by
  unfold fullTurnAngularBound fullTurnRate
  dsimp only
  rw [← mul_assoc (2*T^2) A (t^2),
    show 2*(A*t^2 + (l⁻¹)^2*(2*T^2*A*t^2)) = 2*(A + (l⁻¹)^2*(2*T^2*A))*t^2 by ring]
  exact full_turn_scale _ _ _ _ _ _ _ _ _ ht

/-- Continuity with the mass and the energy scale varying together. -/
private theorem full_turn_rate_continuous (L l b C Q B n A σ : ℝ) :
    Continuous (fun p : ℝ × ℝ => fullTurnRate L l b C Q B n A σ p.1 p.2) := by
  simp only [fullTurnRate,fullTurnScale,div_eq_mul_inv]
  fun_prop

private theorem full_turn_rate_zero (L l b C Q B n A : ℝ) :
    Tendsto (fun σ => fullTurnRate L l b C Q B n A σ 0 0) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun σ => fullTurnRate L l b C Q B n A σ 0 0) := by
    simp only [fullTurnRate,fullTurnScale,zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero,
      mul_zero,add_zero,zero_add,div_eq_mul_inv]
    fun_prop
  have hz : fullTurnRate L l b C Q B n A 0 0 0 = 0 := by
    simp [fullTurnRate,fullTurnScale]
  have ht : Tendsto (fun σ => fullTurnRate L l b C Q B n A σ 0 0)
      (𝓝[>] 0) (𝓝 (fullTurnRate L l b C Q B n A 0 0 0)) := hc.continuousWithinAt
  rwa [hz] at ht

/-- A fixed-radius mass limit suffices for the little-o estimate. -/
theorem full_turn_rate_limit {ι : Type*} {p : Filter ι} {θ M I : ι → ℝ}
    {L l b C Q B n A : ℝ} (ht : Tendsto θ p (𝓝 0)) (hm : Tendsto M p (𝓝 0))
    (h : ∀ᶠ i in p, 0 < θ i ∧ ∀ α τ : ℝ, 0 < α → 0 < τ →
      |I i| ≤ fullTurnAngularBound L l b C Q B n (M i) (A*(θ i)^2) α τ) :
    Tendsto (fun i => I i / θ i) p (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (abs_nonneg _),?_⟩
  intro ε hε
  have pos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  obtain ⟨σ,hσ,hσε⟩ := (pos.and
    ((full_turn_rate_zero L l b C Q B n A).eventually (gt_mem_nhds hε))).exists
  have hlim := ((full_turn_rate_continuous L l b C Q B n A σ).tendsto (0,0)).comp
    (ht.prodMk_nhds hm)
  filter_upwards [h,hlim.eventually (gt_mem_nhds hσε)] with i hi hi'
  change |I i / θ i| < ε
  rw [abs_div,abs_of_pos hi.1,div_lt_iff₀ hi.1,mul_comm ε]
  have hle := hi.2 (Real.sqrt (θ i)) (θ i/σ) (Real.sqrt_pos.mpr hi.1) (div_pos hi.1 hσ)
  rw [full_turn_rate _ _ _ _ _ _ _ _ _ _ _ hi.1] at hle
  exact hle.trans_lt (mul_lt_mul_of_pos_left hi' hi.1)

end RemovableSingularityLean.StableRemoval
