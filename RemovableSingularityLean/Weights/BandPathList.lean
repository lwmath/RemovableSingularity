/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A common ordered list by forward and reverse continuation
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

theorem band_path_list (hp : proper_in S P₀) (hX : MapsTo X I S) (hd : ContinuousOn X I)
    (hr : ∀ t ∈ I, 0 < ‖X t‖) (hn : ∀ t ∈ I, ContDiffAt ℝ 1 n (X t) ∧
      ∀ᶠ z in 𝓝[S] (X t), gapBaseNormal S z z = n z ∨ gapBaseNormal S z z = -n z)
    {R U : ℝ} (hT : 0 < T) (hU : T ≤ U) (hR : U ≤ R)
    (hseg : ∀ t ∈ I, ∀ b : ℝ, |b| ≤ T → bandPoint (X t) (n (X t)) b ∈ P₀)
    (htr : ∀ t ∈ I, bandCrosses S n R (X t))
    (hfin : (bandAtoms S (X 0) (n (X 0)) U).Finite)
    (hl : ∀ t ∈ I, ∀ j ∈ bandAtoms S (X t) (n (X t)) U,
      ∃ a : E3 → ℝ, a (X t) = j ∧ bandContinuation S X n R a ∧
        (|j| ≤ T → |a (X 0)| ≤ U) ∧ (j = 0 → ∀ z, a z = 0)) :
    ∃ (s : Finset ℝ) (a : ℝ → E3 → ℝ), ∀ t ∈ I,
      bandPatch S T (X t) n s a ∧ ∀ j ∈ s, |a j (X t)| ≤ R := by
  classical
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  let s := hfin.toFinset
  have he (j) : j ∈ s ↔ j ∈ bandAtoms S (X 0) (n (X 0)) U := hfin.mem_toFinset
  have hz : (0:ℝ) ∈ s := (he _).mpr ⟨by rw [abs_zero]; exact hT.le.trans hU,
    by simpa only [bandPoint,zero_mul,zero_smul,add_zero] using hX z⟩
  have ha (j) (hj : j ∈ s) := hl 0 z j ((he j).mp hj)
  choose! a ha₀ ha₁ _ ha₂ using ha
  have hcmp {f g : E3 → ℝ} (hf : bandContinuation S X n R f)
      (hg : bandContinuation S X n R g) {r : ℝ} (hr' : r ∈ I) (h : f (X r) < g (X r)) :=
    band_path_order hX hd hr (fun t h => (hn t h).1) htr hf hg hr' h
  refine ⟨s,a,?_⟩
  intro t ht
  have ho : StrictMonoOn (fun j => a j (X t)) s := by
    intro j hj k hk hjk
    exact hcmp (ha₁ j hj) (ha₁ k hk) z (by rwa [ha₀ j hj,ha₀ k hk]) t ht
  refine ⟨band_path_patch hp (hr t ht) (hn t ht).1 (hn t ht).2 (hseg t ht)
    (htr t ht) (hU.trans hR) hz (ha₂ 0 hz rfl) ho
    (fun j hj => ⟨(ha₁ j hj t ht).1,(ha₁ j hj t ht).2.1⟩) ?_,
    fun j hj => (ha₁ j hj t ht).2.2⟩
  intro j hj
  obtain ⟨g,hg,hg',hg₀,_⟩ := hl t ht j ⟨hj.1.trans hU,hj.2⟩
  have hb : g (X 0) ∈ s := (he _).mpr
    ⟨hg₀ hj.1,(hg' 0 z).2.1.self_of_nhdsWithin (hX z)⟩
  refine Finset.mem_image.mpr ⟨_,hb,Eq.trans ?_ hg⟩
  rcases lt_trichotomy (a (g (X 0)) (X t)) (g (X t)) with h|h|h
  · exact ((hcmp (ha₁ _ hb) hg' ht h 0 z).ne (ha₀ _ hb)).elim
  · exact h
  exact ((hcmp hg' (ha₁ _ hb) ht h 0 z).ne (ha₀ _ hb).symm).elim


end RemovableSingularityLean.Weights
