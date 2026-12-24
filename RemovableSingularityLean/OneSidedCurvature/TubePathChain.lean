/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalPath
import RemovableSingularityLean.OneSidedCurvature.TubePathJoin
import Mathlib.Tactic.Linarith

/-!
# Concatenating the short lifts with a uniform speed bound

§6. The source and lifted paths are measured from their
own initial points. A new chart may be chosen at each joint.
Only the separation allowance grows with the number of steps.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set
open scoped ENNReal NNReal

theorem tube_path_chain {T : Set E3} {x y : E3} {L : ℝ≥0} {r : ℝ}
    {R : ℕ → E3 → E3 → Prop} (hr : 0 < r) (hy : y ∈ T) (hstart : R 0 x y)
    (hmono : ∀ n p q, R n p q → R (n+1) p q)
    {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (hN : s ≤ N * (r / 2))
    (γ : ℝ → E3) (hγ : γ 0 = x) (hT : MapsTo γ (Icc 0 s) T)
    (hLip : LipschitzOnWith 1 γ (Icc 0 s))
    (hstep : ∀ n < N, ∀ p ∈ T, ∀ q ∈ T,
      intrinsicEDist T x p ≤ ENNReal.ofReal s →
      intrinsicEDist T y q ≤ ENNReal.ofReal (L * s) →
      R n p q → tubePathLift T p q r L (R (n+1))) :
    ∃ η : ℝ → E3, η 0 = y ∧ MapsTo η (Icc 0 s) T ∧
      LipschitzOnWith L η (Icc 0 s) ∧ ∀ t ∈ Icc 0 s, R N (γ t) (η t) := by
  induction N generalizing s with
  | zero =>
    have he : s = 0 := le_antisymm (by simpa using hN) hs
    subst s
    refine ⟨fun _ => y,rfl,fun _ _ => hy,?_,?_⟩
    · exact (LipschitzWith.const y).lipschitzOnWith.weaken (by simp)
    · intro t ht
      rw [le_antisymm ht.2 ht.1,hγ]
      exact hstart
  | succ n ih =>
    let b := max 0 (s - r / 2)
    have hb : 0 ≤ b := le_max_left _ _
    have hbs : b ≤ s := max_le hs (sub_le_self _ (half_pos hr).le)
    have hbn : b ≤ n * (r / 2) := by
      rw [Nat.cast_succ,add_mul,one_mul] at hN
      exact max_le (mul_nonneg (Nat.cast_nonneg _) (half_pos hr).le) (by linarith only [hN])
    have hbr : s - b < r := by
      have hh : s - r / 2 ≤ b := le_max_right _ _
      linarith only [hh,hr]
    have hsub : Icc (0:ℝ) b ⊆ Icc 0 s := Icc_subset_Icc_right hbs
    have hleft := hT.mono_left hsub
    have hleftLip := hLip.mono hsub
    obtain ⟨η,hη,hm,hl,hR⟩ := ih hb hbn hleft hleftLip
      (fun j hj p hp q hq h₁ h₂ =>
        hstep j (Nat.lt_succ_of_lt hj) p hp q hq (h₁.trans (ENNReal.ofReal_le_ofReal hbs))
          (h₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbs L.coe_nonneg))))
    have hx' := intrinsicEDist_le_of_lipschitzOnWith hb hleft hleftLip
    rw [hγ,NNReal.coe_one,one_mul] at hx'
    have hy' := intrinsicEDist_le_of_lipschitzOnWith hb hm hl
    rw [hη] at hy'
    have he := right_mem_Icc.mpr hb
    have hshift : MapsTo (fun t => b + t) (Icc 0 (s - b)) (Icc 0 s) := by
      intro t ht
      exact ⟨add_nonneg hb ht.1,by linarith only [ht.2]⟩
    obtain ⟨ν,hν,hm',hl',hR'⟩ :=
      hstep n (Nat.lt_succ_self n) (γ b) (hleft he) (η b) (hm he)
        (hx'.trans (ENNReal.ofReal_le_ofReal hbs))
        (hy'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbs L.coe_nonneg)))
        (hR b he) (sub_nonneg.mpr hbs) hbr (γ ∘ fun t => b + t) (by simp)
        (hT.comp hshift) (by
          simpa only [one_mul] using hLip.comp (isometry_add_left b).lipschitzWith.lipschitzOnWith hshift)
    obtain ⟨f,hf,hfT,hfL,hfR⟩ := tube_path_join (P := fun t z => R (n+1) (γ t) z)
      hb hbs hν hm hm' hl hl' (fun t ht => hmono n _ _ (hR t ht)) hR'
    exact ⟨f,hf.trans hη,hfT,hfL,hfR⟩

end RemovableSingularityLean.OneSidedCurvature
