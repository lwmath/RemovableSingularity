/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonStrong
public import RemovableSingularityLean.FiniteGenus.DirectionLocalFrame
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# The local family with a constant boundary value

§3. The implicit source is evaluated at the physical
displacement ht. At zero scale its correction vanishes simultaneously
in a neighborhood of the chosen direction by local uniqueness.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology MeasureTheory Metric Set RemovalCriteria NormedSpace
open scoped ENNReal RealInnerProductSpace

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "Q" => (E3 × ℝ × ℝ)
local notation "L" => Lp ℝ 4 diskVolume

theorem direction_solution (hdir : diskDirichletL4) {F : E3 → E3 → ℝ} {l : ℝ}
    {n : E3} {i : E3 → (Plane →L[ℝ] E3)} {j : Plane →ₗᵢ[ℝ] E3}
    (hn : ‖n‖ = 1) (hi : ContDiffAt ℝ 1 i n) (hij : i n = j.toContinuousLinearMap)
    (ho : ∀ y, ⟪n, j y⟫ = 0)
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (0,n)) (hl : 0 < l)
    (hell : ∀ z, ⟪n, z⟫ = 0 → l * ‖z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F 0)) n z z) :
    ∃ (u : Q → C(K, ℝ)) (g : Q → C(K, Plane)),
      (∀ t : ℝ, ContDiffAt ℝ 1 u (n,0,t) ∧ ContDiffAt ℝ 1 g (n,0,t)) ∧
      (∀ᶠ d in 𝓝 n, ∀ t : ℝ, u (d,0,t) = ContinuousMap.const K t ∧ g (d,0,t) = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 (n,(0 : ℝ)), ∀ t : ℝ, |t| ≤ 1 →
        let x := fun s : ℝ => (q.1,q.2,s)
        ‖u (x t) - ContinuousMap.const K t‖ < ε ∧ ‖g (x t)‖ < ε ∧
        (∃ d, HasDerivAt (fun s => u (x s) - ContinuousMap.const K s) d t ∧ ‖d‖ < ε) ∧
        (∀ y : K, ‖y.val‖ = 1 → u (x t) y = t) ∧
        (∀ y z : K, ‖g (x t) y - g (x t) z‖ ≤ ε * Real.sqrt (dist y z)) ∧
        ∃ W : Fin 2 → Fin 2 → L, diskStrong F q.2 (normalize q.1) (i q.1)
          (u (x t)) (g (x t)) W := by
  have hn₀ := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hc : ContDiffAt ℝ 1 (normalize : E3 → E3) n :=
    ((contDiffAt_norm ℝ hn₀).inv (norm_ne_zero_iff.mpr hn₀)).smul contDiffAt_id
  have he := normalize_eq_self_of_norm_eq_one hn
  obtain ⟨v,p,H,hv,hp,_,hz,hs⟩ :=
    comparison_strong_family (F := F) (I := j) (v := fun _ => 0) (p := fun _ => 0)
      (w := fun _ _ _ => 0) hdir hc hi contDiffAt_const contDiffAt_const
      (fun _ _ => contDiffAt_const) rfl rfl (fun _ _ => rfl) (by rwa [he]) hij
      (by rwa [he]) (by rwa [he]) hl (by rwa [he])
  let r := fun q : Q => (q.1,q.2.1,q.2.1 * q.2.2)
  let u := fun q : Q => v (r q) + ContinuousMap.const K q.2.2
  have hu (q : Q) : u q - ContinuousMap.const K q.2.2 = v (r q) := add_sub_cancel_right _ _
  refine ⟨u, p ∘ r, ?_, ?_, ?_⟩
  · intro t
    have hr : ContDiffAt ℝ 1 r (n,0,t) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (contDiffAt_snd.fst.mul contDiffAt_snd.snd))
    have hr₀ : r (n,0,t) = (n,0,0) := by simp [r]
    have hv' : ContDiffAt ℝ 1 v (r (n,0,t)) := hr₀.symm ▸ hv
    have hp' : ContDiffAt ℝ 1 p (r (n,0,t)) := hr₀.symm ▸ hp
    exact ⟨(hv'.comp _ hr).add
      ((ContinuousLinearMap.const ℝ K : ℝ →L[ℝ] C(K,ℝ)).contDiff.contDiffAt.comp _
        contDiffAt_snd.snd), hp'.comp _ hr⟩
  · filter_upwards [hz] with d hd t
    obtain ⟨h₁,h₂⟩ := hd rfl rfl (fun _ _ => rfl)
    simp [u, r, h₁, h₂]
  · intro ε hε
    filter_upwards [hs ε hε] with q hq t ht
    obtain ⟨h₁,h₂,_,⟨d,hd,hd'⟩,_,hb,hm,hw⟩ := hq t ht
    intro x
    refine ⟨(congrArg norm (hu (x t))).trans_lt h₁, h₂, ⟨d, ?_, hd'⟩, ?_, ?_, ?_⟩
    · simp only [u, x, add_sub_cancel_right]
      exact hd
    · intro y hy
      exact (hb y hy).trans (zero_add _)
    · intro y z
      simpa only [Function.comp_apply, x, r, ContinuousMap.zero_apply, sub_self, norm_zero, add_zero] using hm y z
    · have hzero : diskJet 0 0 (fun _ _ => 0) := by
        simpa using diskJet_const 0
      exact ⟨_, hw hzero⟩

end RemovableSingularityLean.FiniteGenus
