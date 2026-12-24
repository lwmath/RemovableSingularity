/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFanIncoming
import RemovableSingularityLean.IntrinsicFlux.FluxTerminal
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import Mathlib.Tactic.NormNum

/-!
# Identifying a ray by its terminal position and velocity

§5. Each minimizing endpoint supplies an incoming velocity.
Backward uniqueness recovers the center and the initial velocity from
the terminal state. The half-open angular interval then fixes the angle.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal Real RealInnerProductSpace

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

theorem flux_endpoint_prefix {S P : Set E3} {p : E3} {d k δ T θ : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P) (hd : 0 < d) (hk : 0 < k)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2 * d))) (h0 : (A (0, θ)).1 = p)
    (ht : T ∈ Ico (2 * (k * R S d p / 20)) (2 * d))
    (he : fluxRadius S P d k (A (T, θ)).1 = k * R S d p / 20 + T) :
    let γ := fun t => (A (t, θ)).1
    T ∈ Ioo 0 (2 * d) ∧ γ T ∈ S ∧
      (A (T, θ)).2 ∈ fluxIncoming S (fluxRadius S P d k) (γ T) ∧
      ∀ t ∈ Icc 0 T, D S p (γ t) = E t ∧
        fluxRadius S P d k (γ t) = k * R S d p / 20 + t ∧
        fluxEnvelope S P d k (γ t) = fluxCost S d k p (γ t) := by
  intro γ
  have hl : 0 < k * R S d p / 20 := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp)))
    (by norm_num)
  have hT : T ∈ Ioo 0 (2 * d) := ⟨(mul_pos zero_lt_two hl).trans_le ht.1, ht.2⟩
  have hseg : Icc 0 T ⊆ Ioo (-δ) (2 * d) :=
    fun _ h => ⟨(neg_lt_zero.mpr hδ).trans_le h.1, h.2.trans_lt ht.2⟩
  have hu := mass_unit_distance (γ := γ) (V := fun t => (A (t, θ)).2)
    hT.1.le (fun t h => (hA t (hseg h) θ).1)
  rw [show γ 0 = p from h0] at hu
  have hf : fluxEnvelope S P d k (γ T) < ⊤ :=
    (iInf₂_le p hp).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, hu.trans_lt ENNReal.ofReal_lt_top⟩)
  have hE : fluxEnvelope S P d k (γ T) = E (k * R S d p / 20 + T) :=
    (ENNReal.ofReal_toReal hf.ne).symm.trans (congrArg E he)
  exact ⟨hT, (hA T (hseg (right_mem_Icc.mpr hT.1.le)) θ).1.1,
    flux_fan_incoming hs hPS hp hk hδ hA hT h0 hE,
    flux_prefix hs hPS hp hk hδ hA (Ioo_subset_Ico_self hT) h0 hE⟩

theorem flux_endpoint_inj {S P U Z : Set E3} {k d : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hPS : P ⊆ S) (hZ : Z ⊆ P) (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hfan : ∀ p ∈ Z, ∃ (a b : E3) (δ : ℝ), 0 < δ ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 ∧
      MassFlowOn S (A p) (Ioo (-δ) (2 * d)) ∧ (∀ θ, A p (0, θ) = (p, rayDirection a b θ)) ∧
      InjOn (rayDirection a b) (Ioc (-π) π))
    (hstop : ∀ p ∈ Z, let l := k * R S d p / 20
      ∀ θ ∈ Ioc (-π) π, T p θ ∈ Ico (2 * l) (2 * d) ∧
        fluxRadius S P d k (A p (T p θ, θ)).1 = l + T p θ) :
    InjOn (fun q : E3 × ℝ => A q.1 (T q.1 q.2, q.2)) (Z ×ˢ Ioc (-π) π) := by
  rintro ⟨p, θ⟩ ⟨hpZ, hθ⟩ ⟨q, φ⟩ ⟨hqZ, hφ⟩ he
  change A p (T p θ, θ) = A q (T q φ, φ) at he
  obtain ⟨a, b, δ, hδ, _, _, _, hA, h0, hinj⟩ := hfan p hpZ
  obtain ⟨_, _, ε, hε, _, _, _, hB, h1, _⟩ := hfan q hqZ
  have hp₀ : (A p (0, θ)).1 = p := congrArg Prod.fst (h0 θ)
  have hq₀ : (A q (0, φ)).1 = q := congrArg Prod.fst (h1 φ)
  obtain ⟨ht, he₁⟩ := hstop p hpZ θ hθ
  obtain ⟨hu, he₂⟩ := hstop q hqZ φ hφ
  obtain ⟨ht', _, _, hm⟩ := flux_endpoint_prefix hs hPS (hZ hpZ) hd hk hδ hA hp₀ ht he₁
  obtain ⟨hu', _, _, hn⟩ := flux_endpoint_prefix hs hPS (hZ hqZ) hd hk hε hB hq₀ hu he₂
  have h := flux_terminal
    (γ := fun t => (A p (t, θ)).1) (V := fun t => (A p (t, θ)).2)
    (β := fun t => (A q (t, φ)).1) (W := fun t => (A q (t, φ)).2)
    hs hp ho hPS hd hk hsep (show (A p (0, θ)).1 ∈ P by rw [hp₀]; exact hZ hpZ)
    (show (A q (0, φ)).1 ∈ P by rw [hq₀]; exact hZ hqZ)
    (fun t h => (hA t h θ).1) (fun t h => (hB t h φ).1) hδ hε
    (Ioo_subset_Ico_self ht') (Ioo_subset_Ico_self hu')
    (fun t h => by simpa only [hp₀] using (hm t h).2.2)
    (fun t h => by simpa only [hq₀] using (hn t h).2.2)
    (by simpa only [hp₀] using (hm _ (right_mem_Icc.mpr ht'.1.le)).1)
    (by simpa only [hq₀] using (hn _ (right_mem_Icc.mpr hu'.1.le)).1)
    (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hpq : p = q := hp₀.symm.trans (h.1.trans hq₀)
  have hv : (A p (0, θ)).2 = (A q (0, φ)).2 := h.2.2.2 (left_mem_Icc.mpr ht'.1.le)
  rw [← hpq, h0, h0] at hv
  exact Prod.ext hpq (hinj hθ hφ hv)

end RemovableSingularityLean.IntrinsicFlux
