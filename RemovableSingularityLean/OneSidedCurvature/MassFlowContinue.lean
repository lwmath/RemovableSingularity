/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuing a geodesic family across an intrinsic ball

§2 and §4. Unit speed puts every restart point inside
the prescribed compact surface region. The local existence time on
that set works for all initial angles at every restart.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Phase" => Plane × Plane

local notation "Q" => ℝ × ℝ
local notation "State" => E3 × E3

variable {S U K : Set E3} {z : E3} {v : ℝ → E3} {s T : ℝ}

theorem mass_unit_distance {γ V : ℝ → E3} (hs : 0 ≤ s)
    (h : ∀ t ∈ Icc 0 s, MassUnitAt S γ V t) :
    intrinsicEDist S (γ 0) (γ s) ≤ ENNReal.ofReal s := by
  have hl : LipschitzOnWith 1 γ (Icc 0 s) := by
    refine (convex_Icc 0 s).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := V) (fun _ ht => (h _ ht).2.2.1.hasDerivWithinAt) ?_
    intro t ht
    change ‖V t‖ ≤ 1
    exact (h t ht).2.1.le
  simpa only [NNReal.coe_one, one_mul] using intrinsicEDist_le_of_lipschitzOnWith hs
    (fun _ ht => (h _ ht).1) hl

/-- All the specified directions travel to any time less than T. No
curvature, injectivity, or minimizing condition on the rays is required. -/
theorem mass_flow_family (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hk : IsCompact K) (hks : K ⊆ S) (hz : z ∈ K)
    (hi : ∀ y ∈ S, intrinsicEDist S z y < ENNReal.ofReal T → y ∈ K)
    (hv : ContDiff ℝ 1 v) (htan : ∀ θ, ‖v θ‖ = 1 ∧ MassTangent S z (v θ)) :
    ∃ (R : ℝ) (F : Q → State), 0 < R ∧
      (∀ θ, F (0, θ) = (z, v θ)) ∧ MassFlowOn S F (Ioo (-R) T) := by
  obtain ⟨R, hr, hflow⟩ := mass_local_family hs hp ho hk hks
  let E (b : ℝ) := ∃ F : Q → State, (∀ θ, F (0, θ) = (z, v θ)) ∧
    MassFlowOn S F (Ioo (-R) b)
  have shorten {b : ℝ} (hb : T ≤ b) (h : E b) : E T := by
    obtain ⟨F, h0, hF⟩ := h
    exact ⟨F, h0, fun t ht => hF t (Ioo_subset_Ioo le_rfl hb ht)⟩
  have step {b : ℝ} (hb : R ≤ b) (hlt : b < T) (h : E b) : E (b + R / 2) := by
    obtain ⟨F, h0, hF⟩ := h
    let s := b - R / 2
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hsb : s < b := sub_lt_self _ (half_pos hr)
    have hsi : s ∈ Ioo (-R) b := ⟨(neg_lt_zero.mpr hr).trans_le hs0, hsb⟩
    let f := fun θ => F (s, θ)
    have hf : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.mpr fun θ =>
      (hF s hsi θ).2.comp θ (contDiffAt_const.prodMk contDiffAt_id)
    have hm (θ : ℝ) : (f θ).1 ∈ K ∧ ‖(f θ).2‖ = 1 ∧ MassTangent S (f θ).1 (f θ).2 := by
      have ha := (hF s hsi θ).1
      refine ⟨hi _ ha.1 ?_, ha.2.1,
        fun r => (F (r, θ)).1, s, rfl, ha.2.2.1,
        (isOpen_Ioo.eventually_mem hsi).mono fun _ ht => (hF _ ht θ).1.1⟩
      have hd := mass_unit_distance hs0 fun t ht => (hF t
        ⟨(neg_lt_zero.mpr hr).trans_le ht.1, ht.2.trans_lt hsb⟩ θ).1
      rw [h0] at hd
      exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0).mpr (hsb.trans hlt))
    obtain ⟨G, hG0, hG⟩ := hflow s f hf hm
    have hg := hF.glue hG hs hp ho hsi hr (fun θ => (hG0 θ).symm)
    rw [show s + R = b + R / 2 by dsimp [s]; ring] at hg
    exact ⟨_, fun θ => (ite_eq_left hs0).trans (h0 θ), hg⟩
  have h (n : ℕ) : E T ∨ E (R + n * (R / 2)) := by
    induction n with
    | zero =>
      obtain ⟨F, h0, hF⟩ := hflow 0 (fun θ => (z, v θ)) (contDiff_const.prodMk hv)
        (fun θ => ⟨hz, htan θ⟩)
      simp only [zero_sub, zero_add] at hF
      exact Or.inr (by simpa using (show E R from ⟨F, h0, hF⟩))
    | succ n ih =>
      rcases ih with h | h
      · exact Or.inl h
      rcases le_or_gt T (R + n * (R / 2)) with hle | hlt
      · exact Or.inl (shorten hle h)
      have hlo : R ≤ R + n * (R / 2) :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (half_pos hr).le)
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact Or.inr (step hlo hlt h)
  obtain ⟨n, hn⟩ := exists_nat_gt (T / (R / 2))
  have hle : T ≤ R + n * (R / 2) :=
    ((div_lt_iff₀ (half_pos hr)).mp hn).le.trans (le_add_of_nonneg_left hr.le)
  obtain ⟨F, h0, hF⟩ := (h n).elim id (shorten hle)
  exact ⟨R, F, hr, h0, hF⟩

end RemovableSingularityLean.OneSidedCurvature
