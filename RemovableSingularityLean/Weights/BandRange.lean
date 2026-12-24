/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCrossings
import Mathlib.Tactic.Linarith

/-!
# Bounds for the count on each segment

§6. The threshold is independent of the total mass.
Any upper bound at least one for the sum on this particular segment
gives the lower estimate. A uniform bound across segments requires
the separate disjoint-graph argument at §6.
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


open OrderedLine MeasureTheory

theorem band_phi_bounds {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ)
    {k : ℝ → ℝ} (hk : Continuous k) (hsupp : Function.support k ⊆ Icc (-1) 1)
    (hnn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (he : Function.Even k)
    {J α c : ℝ} (hJ : 0 < J) (ha : 0 < α) (ha' : α ≤ 1)
    (hc : 0 ≤ c) (hc' : c < 1) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ W : E3 → ℝ, (∀ y ∈ countDomain S M δ i, 0 < W y) →
      ∀ x ∈ countDomain S M δ (i+1),
      ∀ n : E3, n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      let θ := bandExponent α c i
      let L := δ (i+1)*M
      let T := bandLength L
      let Φ := bandPhi S W k θ L J x n
      Φ ≤ L ∧ ∀ C : ℝ, 1 ≤ C →
        (∑ y ∈ bandSupport S x n T, bandMass W x n y) ≤ C → -log C ≤ Φ := by
  refine (Finset.eventually_all _).mpr ?_
  intro i hi
  filter_upwards [band_crossings hs hp h hd hstep N hk hsupp hnn hone hJ ha hc',
    eventually_ge_atTop (2 * J / δ (i+1))] with M hM hL
  intro W hw x hx n hn θ L T Φ
  obtain ⟨_,_,_,_,_,_,hm,h0,hθ,hΦ⟩ := hM i hi W hw x hx n hn
  have hl : 2 * J ≤ L := (div_le_iff₀' (hd (i+1))).mp hL
  have hl' : 0 < L := by linarith only [hJ,hl]
  have hθ' : θ ≤ 1 := (mul_le_of_le_one_right ha.le
    (pow_le_one₀ (sub_pos.mpr hc').le (sub_le_self _ hc))).trans ha'
  have ht : 0 < T := exp_pos _
  have ht' : T ≤ 1 := exp_le_one_iff.mpr (by linarith only [hl'])
  have ht'' : exp (-L+J) ≤ T ^ θ := by
    change exp (-L+J) ≤ (exp (-(1/20)*L)) ^ θ
    rw [← exp_mul,exp_le_exp]
    linarith only [hl,hl',mul_le_mul_of_nonneg_left hθ' hl'.le]
  have hg := continuous_scaledKernel hk L J
  have hg' := scaledKernel_support hsupp hJ L
  have hg0 := scaledKernel_nonneg hnn hJ L
  unfold Φ
  rw [hΦ]
  refine ⟨logAverage_le_of_cap hm h0 hθ ht ht' hg hg' hg0,?_⟩
  intro C hC hsum
  refine neg_log_le_logAverage hm h0 hθ (WithTop.coe_pos.mpr ht) hg hg' hg0
    ((integral_scaledKernel hJ k L).trans hone)
    (integral_scaledKernel_mul_id hk hsupp he hone hJ L) hsum ?_
  intro t heq
  obtain rfl : T = t := WithTop.coe_injective heq
  exact ht''.trans (le_mul_of_one_le_left (rpow_nonneg ht.le _) hC)

end RemovableSingularityLean.Weights
