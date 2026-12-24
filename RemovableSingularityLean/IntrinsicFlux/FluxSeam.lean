/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFan
import Mathlib.Tactic.Linarith

/-!
# Angular representatives across the seam

§5. Uniqueness of geodesics gives periodicity in both position
and velocity. Translating a parameter neighborhood by a full turn
preserves the time recovered by a local inverse at the chosen angle.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped Real

local notation "Q" => ℝ × ℝ

/-- Use the positive endpoint as the representative of the seam. -/
@[expose] noncomputable def fluxRep (q : Q) : Q := by
  classical
  exact (q.1, if q.2 = -π then π else q.2)

theorem flux_rep_angle {q : Q} (h : q.2 ∈ Icc (-π) π) :
    (fluxRep q).2 ∈ Ioc (-π) π := by
  by_cases he : q.2 = -π
  · rw [fluxRep, ite_eq_left he]
    exact ⟨(neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos, le_rfl⟩
  rw [fluxRep, ite_eq_right he]
  exact ⟨lt_of_le_of_ne h.1 (Ne.symm he), h.2⟩

theorem flux_seam {S U : Set E3} {p a b : E3} {d δ : ℝ} {A : Q → E3 × E3}
    {G : Q → E3 → Q} {q : Q}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U) (hδ : 0 < δ)
    (hA : MassFlowOn S A (Ioo (-δ) (2 * d)))
    (h0 : ∀ θ, A (0, θ) = (p, rayDirection a b θ)) (ht : q.1 ∈ Ioo 0 (2 * d))
    (hg : ∀ᶠ w in 𝓝 (fluxRep q), G (fluxRep q) (A w).1 = w) :
    A (fluxRep q) = A q ∧ ∀ᶠ w in 𝓝 q, (G (fluxRep q) (A w).1).1 = w.1 := by
  by_cases he : q.2 = -π
  case neg =>
    have hq : fluxRep q = q := by rw [fluxRep, ite_eq_right he]
    rw [hq] at hg ⊢
    exact ⟨rfl, hg.mono fun _ h => congrArg Prod.fst h⟩
  let τ := fun w : Q => (w.1, w.2 + 2 * π)
  have hτ : τ q = fluxRep q := by
    rw [fluxRep, ite_eq_left he]
    exact Prod.ext rfl (show q.2 + 2 * π = π by linarith only [he])
  have hzero : (0 : ℝ) ∈ Ioo (-δ) (2 * d) := ⟨neg_lt_zero.mpr hδ, ht.1.trans ht.2⟩
  have hper (w : Q) (hw : w.1 ∈ Ioo (-δ) (2 * d)) : A (τ w) = A w := by
    have hinit : A (0, w.2 + 2 * π) = A (0, w.2) := by
      rw [h0, h0, rayDirection, rayDirection, Real.cos_add_two_pi, Real.sin_add_two_pi]
    obtain ⟨hx, hv⟩ := mass_unit_unique hs hp ho isOpen_Ioo isPreconnected_Ioo
      (fun r hr => (hA r hr (w.2 + 2 * π)).1) (fun r hr => (hA r hr w.2).1)
      hzero (congrArg Prod.fst hinit) (congrArg Prod.snd hinit) w.1 hw
    exact Prod.ext hx hv
  have hq : q.1 ∈ Ioo (-δ) (2 * d) := ⟨hzero.1.trans ht.1, ht.2⟩
  have hc : Continuous τ := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hlim : Tendsto τ (𝓝 q) (𝓝 (fluxRep q)) := hτ ▸ hc.tendsto q
  refine ⟨(congrArg A hτ.symm).trans (hper q hq), ?_⟩
  filter_upwards [hlim.eventually hg, (continuous_fst.tendsto q).eventually
    (isOpen_Ioo.eventually_mem hq)] with w hw hw'
  rw [hper w hw'] at hw
  have h := congrArg Prod.fst hw
  exact h

end RemovableSingularityLean.IntrinsicFlux
