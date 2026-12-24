/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCoreNext
public import RemovableSingularityLean.Weights.BandPositive
public import RemovableSingularityLean.Weights.BandIterateRegular
public import RemovableSingularityLean.Weights.BandRange

/-!
# Positive normalizers and unit mass through every finite stage

§6. For existence alone the upper
bound on the count suffices. The strict cores have positive measure
from the initial density. No inverse moment of an updated weight
or quantitative upper bound on its normalizer is used here.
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
open RemovalCriteria
variable {α ρ : ℝ}

theorem band_normalizers (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ)
    (hk : Continuous k) (hsupp : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (he : Function.Even k) (hJ : 0 < J)
    (ha : 0 < α) (ha' : α ≤ 1) (hc : 0 ≤ c) (hu : c < 1) :
    ∀ᶠ M : ℝ in atTop, ∀ ε : ℝ, 0 < initialMass S α ε M →
      IntegrableOn (initialWeight S α ε M) (S ∩ initialBand M 0) radialMeasure →
      (∫ x in S ∩ initialBand M 0, initialWeight S α ε M x ∂radialMeasure) = 1 →
      (∀ i ∈ Finset.range N, radialMeasure (countCore S M δ (i+1)) ≠ 0) →
      let W := bandIterate S α ε M δ k J c
      let Φ := fun i => countPhi S (W i) k (bandExponent α c i) (δ (i+1)*M) J
      ∀ i ≤ N, (∀ l < i, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) ∧
        IntegrableOn (W i) (countCore S M δ i) radialMeasure ∧
        (∫ x in countCore S M δ i, W i x ∂radialMeasure) = 1 := by
  filter_upwards [band_core_next hs hp h hd hstep N,
    band_iterate_regular E3 hs hp h hd hstep N hk hsupp hn hone hJ,
    band_phi_bounds hs hp h hd hstep N hk hsupp hn hone he hJ ha ha' hc hu]
      with M hnext hreg hphi
  intro ε hmass hinit hunit hvol W Φ i hi
  induction i with
  | zero =>
    rw [count_core_zero]
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,hinit,hunit⟩
  | succ i ih =>
    have hi' : i < N := hi
    have hj := Finset.mem_range.mpr hi'
    obtain ⟨hz,hiW,_⟩ := ih hi'.le
    obtain ⟨hw,_,hΦ,_⟩ := hreg α ε c ha hu hmass i hi' hz
    have hr := count_core_subset S M δ (i+1)
    have hsub := hr.trans (hnext i hj)
    have hprior := hsub.trans (count_core_subset S M δ i)
    obtain ⟨hz',hint,hone'⟩ := band_positive (count_core_measurable hs hp _ _ _) (hvol i hj) hc
      (fun x hx => hw x (hprior hx)) (hiW.mono_set hsub) (band_core_continuous hs hΦ)
      (L := δ (i+1)*M) (fun x hx => (hphi i hj (W i) hw x (hr hx) _ (Or.inl rfl)).1)
    refine ⟨?_,hint,hone'⟩
    intro l hl
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt|rfl
    · exact hz _ hlt
    exact hz'

end RemovableSingularityLean.Weights
