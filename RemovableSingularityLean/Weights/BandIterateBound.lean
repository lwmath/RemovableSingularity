/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBudget
public import RemovableSingularityLean.Weights.BandStepBound
public import RemovableSingularityLean.Weights.BandIterateRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted estimate on every normalized prefix of the iteration

§6. Use the actual count domains and core normalizers.
Only normalizers strictly before the requested weight are needed.
The separate logarithmic height bound is used at noncentral hits.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}

theorem band_iterate_bound (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ)
    (hk : Continuous k) (hsupp : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hJ : 0 < J)
    {α ρ : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (hc : 0 ≤ c) (hu : c < 1)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hρ : 0 < ρ) :
    ∀ᶠ M : ℝ in atTop, 0 < initialMass S α ε M →
      (∀ z ∈ S, ‖bandZ S (initialWeight S α ε M) α z‖ ≤ ε) →
      (∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
        ∀ p n s a, bandFrame S M δ i x p n s a → ∀ y ∈ s, y ≠ 0 →
          relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ C) →
      let W := bandIterate S α ε M δ k J c
      let Φ := fun i => countPhi S (W i) k (bandExponent α c i) (δ (i+1)*M) J
      ∀ i ≤ N, (∀ l < i, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) →
      ∀ x ∈ countDomain S M δ i, relativeCurvatureRadius S x * ‖bandZ S (W i)
        (bandExponent α c i) x‖ ≤ bandBudget α c C ε ρ i := by
  have hA := band_budget_nonneg ha hc hu hC hε hρ.le
  have steps := (Finset.eventually_all (Finset.range N)).mpr fun j _ =>
    band_step_bound hs h hd N (hA j) hρ hk hsupp hn hone hJ
  filter_upwards [steps,band_frame hs hp h hd hstep N,
    band_iterate_regular E3 hs hp h hd hstep N hk hsupp hn hone hJ] with M hm hf hreg
  intro hmass hinit hY W Φ i hi hz
  induction i with
  | zero =>
    intro x hx
    have hr : 0 < ‖x‖ := hx.1.2.1
    have hd' : relativeCurvatureRadius S x ≤ 1 := (div_le_iff₀ hr).mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [hr]))
    refine (mul_le_of_le_one_left (norm_nonneg _) hd').trans ?_
    simpa only [bandBudget,W,bandIterate,bandExponent,pow_zero,mul_one] using hinit x hx.1.1
  | succ i ih =>
    have hi' : i < N := hi
    have hj := Finset.mem_range.mpr hi'
    have hz' : (∀ l < i, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) :=
      fun l hl => hz l (Nat.lt_succ_of_lt hl)
    obtain ⟨hw,hreg',_⟩ := hreg α ε c ha hu hmass i hi' hz'
    have hθ : 0 < bandExponent α c i := mul_pos ha (pow_pos (sub_pos.mpr hu) _)
    have hθ' : bandExponent α c i ≤ 1 := (mul_le_of_le_one_right ha.le
      (pow_le_one₀ (sub_pos.mpr hu).le (sub_le_self 1 hc))).trans ha'
    intro x hx
    obtain ⟨p,n,s,a,hf'⟩ := hf i hj x hx
    have hnext := hm i hj i hj x hx p n s a hf' (W i) (bandExponent α c i) hθ hθ'
      (ih hi'.le hz') hw hreg' _ c (hz i (Nat.lt_succ_self _)) hc C hC (hY i hj x hx p n s a hf')
    rw [band_exponent_step,bandBudget]
    exact hnext

end RemovableSingularityLean.Weights
