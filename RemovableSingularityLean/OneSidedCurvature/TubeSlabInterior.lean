/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLGraph
public import RemovableSingularityLean.OneSidedCurvature.HigherGraphEquation
import RemovableSingularityLean.Foundations.Localization

/-!
# Interior regularity for a graph in an open slab

§4. Restrict the stationary surface to the open region
containing the graph. The local scalar equation on this patch gives
the same interior estimates on the rescaled unit disk for every
fixed slope bound.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter Topology InnerProductSpace RemovalCriteria LocalGeometry
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1

private theorem tube_slab_stationary_patch {F : E3 → E3 → ℝ} {S U : Set E3}
    (h : stationary F S U) : stationary F (S ∩ U) U := by
  intro X hx A ha hk hau hs
  obtain ⟨ε,Φ,E,hε,hφ,hf,hen,hg⟩ := h X hx A ha hk hau hs
  refine ⟨ε,Φ,E,hε,hφ,hf,?_,hg⟩
  intro t htime
  have he : (Φ t '' S) ∩ A = (Φ t '' (S ∩ U)) ∩ A := by
    rw [variation_flow_inter hx hφ hf hs htime,variation_flow_inter hx hφ hf hs htime,
      inter_assoc,inter_eq_self_of_subset_right (subset_closure.trans hau)]
  refine (hen t htime).congr_surface fun x hxa => ?_
  filter_upwards [ha.mem_nhds hxa] with y hya
  simpa only [mem_inter_iff,hya,and_true] using Set.ext_iff.mp he y

/-- Only the image of the graph needs to lie in the open region of stationarity. -/
theorem tube_slab_interior {l L : ℝ} (hl : 0 < l) (hL : 0 < L)
    (M : ℝ) {r p γ : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
    ∀ (S : Set E3), embedded_surface S → ∀ U : Set E3, IsOpen U → U ⊆ Ω → stationary F S U →
    ∀ (q n : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 u y) →
      (∀ y ∈ ball 0 1, ‖fderiv ℝ u y‖ ≤ M) →
      (∀ y ∈ ball 0 1, q + t • (i y + u y • n) ∈ U) →
      (let g := fun y => q + t • (i y + u y • n)
       ∀ y ∈ ball 0 1, g y ∈ S ∧ g '' ball 0 1 ∈ 𝓝[S] (g y)) →
      let B := ball (0 : Plane) r
      let μ := volume.restrict B
      let q := ENNReal.ofReal p
      let U := fun x => u x - u 0
      let P := fun j x => fderiv ℝ u x (e j)
      let H := fun i j x => fderiv ℝ (fderiv ℝ u) x (e i) (e j)
      let T := fderiv ℝ (fderiv ℝ u)
      ∃ g : Fin 2 → Fin 2 → Fin 2 → Plane → ℝ,
        MemLp U q μ ∧ (∀ i j k, MemLp (P j) q μ ∧ MemLp (H i j) q μ ∧ MemLp (g i j k) q μ) ∧
        (∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∀ i j k, (∫ x in B, P j x * φ x) = -(∫ x in B, U x * fderiv ℝ φ x (e j)) ∧
            (∫ x in B, H i j x * φ x) = -(∫ x in B, P j x * fderiv ℝ φ x (e i)) ∧
            (∫ x in B, g i j k x * φ x) = -(∫ x in B, H i j x * fderiv ℝ φ x (e k))) ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖T x - T y‖ ≤ C * dist x y ^ γ) ∧
        lpNorm U q μ + (∑ j, lpNorm (P j) q μ) + (∑ i, ∑ j, lpNorm (H i j) q μ) +
          (∑ i, ∑ j, ∑ k, lpNorm (g i j k) q μ) +
          (⨆ x : B, |U x|) + (⨆ x : B, ‖fderiv ℝ u x‖) + (⨆ x : B, ‖T x‖) +
          (⨆ x : B, ⨆ y : B, ‖T x - T y‖ / dist (x : Plane) y ^ γ) ≤ C := by
  obtain ⟨C,hC,hb⟩ := graphbound_of_graph_equation hl hL M hr hr' hp hγ hγ'
  refine ⟨C,hC,?_⟩
  intro F hlow hh hf hu hell S hs U ho hU hst q n t i u ht ht' hn hi hc hd hpos hS
  have hst' := massStationary.of_open ho inter_subset_right (tube_slab_stationary_patch hst)
  have hpos' := fun y hy => hU (hpos y hy)
  have heq := higher_graph_equation hl hlow hh hf (hs.inter_open ho) hst' ht hn hi hc hpos'
    (fun y hy => ⟨⟨(hS y hy).1,hpos y hy⟩,nhdsWithin_mono _ inter_subset_left (hS y hy).2⟩)
  refine hb F hh hf hu hell q n t i u ht ht' hn hi hc hd hpos' ?_
  intro G J y hy H
  exact Or.inl ((graphbound_density_equation hh hf hn hi (hc y hy) (hpos' y hy)).mpr (heq y hy))

end RemovableSingularityLean.OneSidedCurvature
