/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandIterate

/-!
# Induction of C¹ regularity on the shrinking bands

§6. To differentiate through step i we use positive
normalizers from earlier steps only. The new normalizer is
needed for positivity of the resulting weight.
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

variable {S : Set E3} {k : ℝ → ℝ} {J α ε c : ℝ}

theorem band_iterate_regular (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ)
    (hk : Continuous k) (hsupp : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hJ : 0 < J) :
    ∀ᶠ M : ℝ in atTop, ∀ α ε c : ℝ, 0 < α → c < 1 → 0 < initialMass S α ε M →
      let W := bandIterate S α ε M δ k J c
      let Φ := fun i => countPhi S (W i) k (bandExponent α c i) (δ (i+1)*M) J
      ∀ i < N, (∀ j < i, 0 < countNormalizer (countCore S M δ (j+1)) (W j) (Φ j) c) →
        (∀ y ∈ countDomain S M δ i, 0 < W i y) ∧
        bandRegular X S (countDomain S M δ i) (W i) ∧
        bandRegular X S (countDomain S M δ (i+1)) (Φ i) ∧
        bandRegular X S (countDomain S M δ (i+1)) (W (i+1)) := by
  filter_upwards [band_regular X hs hp h hd hstep N hk hsupp hn hone hJ,
    band_domains hs hp h hd hstep N] with M hreg hdom
  intro α ε c ha hc hmass W Φ
  have he (j) (hj : j < N) (y) (hy : y ∈ countDomain S M δ (j+1)) :
      y ∈ countDomain S M δ j := by
    obtain ⟨h0,_,hh⟩ := hdom j (Finset.mem_range.mpr hj) y hy _ (Or.inl rfl)
    simpa only [bandPoint,zero_mul,zero_smul,add_zero] using (hh 0 h0).1
  have hprev (i : ℕ) (hi : i ≤ N)
      (hz : ∀ j < i, 0 < countNormalizer (countCore S M δ (j+1)) (W j) (Φ j) c) :
      (∀ y ∈ countDomain S M δ i, 0 < W i y) ∧ bandRegular X S (countDomain S M δ i) (W i) := by
    induction i with
    | zero => exact ⟨band_initial_pos hmass δ,band_initial_regular X S α ε M δ⟩
    | succ i ih =>
      have hi' : i < N := hi
      obtain ⟨hpos,hc'⟩ := ih hi'.le (fun j hj => hz j (Nat.lt_succ_of_lt hj))
      have hθ : 0 < bandExponent α c i := mul_pos ha (pow_pos (sub_pos.mpr hc) _)
      refine ⟨fun y hy => ?_,(hreg i (Finset.mem_range.mpr hi') (W i) hpos hc' _
        hθ (countCore S M δ (i+1)) c).2⟩
      exact mul_pos (hz i (Nat.lt_succ_self _))
        (mul_pos (hpos y (he i hi' y hy)) (exp_pos _))
  intro i hi hz
  obtain ⟨hpos,hc'⟩ := hprev i hi.le hz
  have hθ : 0 < bandExponent α c i := mul_pos ha (pow_pos (sub_pos.mpr hc) _)
  exact ⟨hpos,hc',hreg i (Finset.mem_range.mpr hi) (W i) hpos hc' _
    hθ (countCore S M δ (i+1)) c⟩

end RemovableSingularityLean.Weights
