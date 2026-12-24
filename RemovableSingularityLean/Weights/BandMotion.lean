/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.OrderClosed

/-!
# Local control of moving masses and positions

§6. Combine the logarithms of the masses and the scaled logarithms
of the noncentral distances into one differentiable map. The product norm
bounds every coordinate with the same constant.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Finset
open scoped Topology

theorem band_motion {s : Finset ℝ} {i : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {m a : ℝ → X → ℝ} {θ : ℝ} (hθ : 0 < θ) (hi : i ∈ s)
    (hinj : Set.InjOn (fun y => a y x) s) (ha₀ : ∀ᶠ z in 𝓝 x, a i z = 0)
    (hc : ∀ y ∈ s, ContinuousAt (a y) x)
    (hv : ∀ y ∈ s, DifferentiableAt ℝ (fun z => log (m y z)) x)
    (hd : ∀ y ∈ s, y ≠ i → DifferentiableAt ℝ (fun z => log |a y z|) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 x, Set.InjOn (fun y => a y z) s ∧
      (∀ y ∈ s, y ≠ i → (0 < a y z ↔ 0 < a y x)) ∧
      (∀ y ∈ s, |log (m y z) - log (m y x)| ≤ C * ‖z - x‖) ∧
      (∀ y ∈ s, y ≠ i → |log |a y z| - log (|a y x|)| ≤ C * ‖z - x‖ / θ) := by
  let F : X → ↥s → ℝ := fun z y => log (m y z)
  let G : X → ↥(s.erase i) → ℝ := fun z y => log |a y z| * θ
  have hf : DifferentiableAt ℝ F x := differentiableAt_pi.mpr fun y => hv y y.property
  have hg : DifferentiableAt ℝ G x := by
    refine differentiableAt_pi.mpr fun y => ?_
    obtain ⟨hy,hy'⟩ := mem_erase.mp y.property
    exact (hd y hy' hy).mul_const θ
  obtain ⟨C,hC,hb⟩ := (hf.prodMk hg).isBigO_sub.exists_pos
  have hlt : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, ∀ w ∈ s, a y x < a w x → a y z < a w z := by
    refine (Finset.eventually_all _).mpr fun y hy =>
      (Finset.eventually_all _).mpr fun w hw => ?_
    by_cases h : a y x < a w x
    · exact ((hc y hy).eventually_lt (hc w hw) h).mono fun _ hz _ => hz
    exact Eventually.of_forall fun _ h' => (h h').elim
  refine ⟨C,hC,?_⟩
  filter_upwards [ha₀,hlt,hb.bound] with z hz hl hbz
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy w hw he
    rcases lt_trichotomy (a y x) (a w x) with h|h|h
    · exact ((hl y hy w hw h).ne he).elim
    · exact hinj hy hw h
    exact ((hl w hw y hy h).ne he.symm).elim
  · intro y hy hne
    have hne' : a y x ≠ a i x := fun he => hne (hinj hy hi he)
    rcases hne'.lt_or_gt with h|h
    · exact iff_of_false (hl y hy i hi h |>.trans_eq hz).not_gt
        (h.trans_eq ha₀.self_of_nhds).not_gt
    exact iff_of_true (hz.symm.trans_lt (hl i hi y hy h)) (ha₀.self_of_nhds.symm.trans_lt h)
  · intro y hy
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (F z - F x) ⟨y,hy⟩).trans ((norm_fst_le _).trans hbz)
  intro y hy hne
  have he := (norm_le_pi_norm (G z - G x) ⟨y,mem_erase.mpr ⟨hne,hy⟩⟩).trans
    ((norm_snd_le _).trans hbz)
  rw [le_div_iff₀ hθ]
  simpa only [G,Pi.sub_apply,Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_pos hθ] using he

end RemovableSingularityLean.Weights
