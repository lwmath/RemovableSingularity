/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxMinimum
import Mathlib.Tactic.Linarith

/-!
# Finite smooth branches for the selected intrinsic cells

§5. Select one family of centers on the two compact
enlargements. Away from the centers its shifted radius is locally a
finite minimum of C² functions with unit tangential gradients. The
centers, separation and fourfold bounds are retained for the cores.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real
local notation "Q" => ℝ × ℝ

open Metric
local notation "B" => Metric.ball (0 : E3) 1

theorem flux_cells {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r k₀ : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧ 0 < k₀ ∧ k₀ ≤ 1 / 128 ∧
      ∀ {k : ℝ}, 0 < k → k ≤ k₀ → ∀ {S U V K L : Set E3} {d : ℝ},
      embedded_surface S → FluxPatchStationary F S → proper_in S U → IsOpen U → IsOpen V →
      IsCompact K → K ⊆ U ∩ ball (0 : E3) (1 / 4) → IsCompact L → L ⊆ U →
      0 < d → d ≤ r →
      (∀ x ∈ S ∩ V, closedBall x d ⊆ K) → (∀ p ∈ S ∩ K, closedBall p (2*d) ⊆ L) →
      ∃ P : Set E3, P.Finite ∧ P ⊆ S ∩ K ∧
        P.PairwiseDisjoint (fun p => {x ∈ S | D S p x < E (k * R S d p)}) ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q) ∧
        (∀ p ∈ P, ∀ x ∈ S, D S p x ≤ E (4 * (k * R S d p)) →
          d / 2 ≤ R S d p * (1 + gapBaseCurvature S x) ∧
          R S d p * (1 + gapBaseCurvature S x) ≤ 2) ∧
        (∀ p ∈ P, ∀ x ∈ S, D S p x ≤ E (2 * (k * R S d p / 20)) →
          (fluxRadius S P d k x)⁻¹ ≤ 40 / (k * d) * (1 + gapBaseCurvature S x)) ∧
        (∀ x ∈ S ∩ V, fluxEnvelope S P d k x < ⊤ ∧
          k * R S d x / 20 ≤ fluxRadius S P d k x ∧
          fluxRadius S P d k x ≤ 5 / 4 * R S d x ∧
          fluxRadius S P d k x ≤ (1 + 2*k + k/20) * d ∧ fluxRadius S P d k x < 2*d) ∧
        (∀ x ∈ S ∩ V, ∀ y ∈ S ∩ V,
          edist (fluxRadius S P d k x) (fluxRadius S P d k y) ≤ D S x y) ∧
        ∀ x ∈ S ∩ V, x ∉ P →
          ∃ C : Set (E3 → ℝ), C.Finite ∧ C.Nonempty ∧
            (∀ u ∈ C, ∀ v ∈ C, u x = v x → gapBaseGradient S u x = gapBaseGradient S v x → u = v) ∧
            (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
            ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
              ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1 ∧
                fluxRadius S P d k y ≤ u y := by
  obtain ⟨r,hr,hr',hmin⟩ := flux_local_minimum hl hb hh hf hell
  obtain ⟨a,ha,_,hw⟩ := flux_window hl hb hh hf hell
  refine ⟨r,min a (1/128),hr,hr',by positivity,min_le_right _ _,?_⟩
  intro k hk hk' S U V K L d hs hstat hp ho hv hK hKU hL hLU hd hd' hm hn
  obtain ⟨P,hP,hPK,hdis,hsep,hfour,hinv,hbnd,hlip⟩ :=
    hw hk (hk'.trans (min_le_left _ _)) hs hstat hp hK hKU hL hLU hd (hd'.trans hr') hm
      (fun p h => (closedBall_subset_closedBall (by linarith only [hd] : d ≤ 2*d)).trans (hn p h))
  refine ⟨P,hP,hPK,hdis,hsep,hfour,hinv,hbnd,hlip,?_⟩
  intro x hx hx'
  refine hmin hs hp ho hstat hL hLU ?_ hP (hPK.trans inter_subset_left)
    (fun p h => mem_ball_zero_iff.mp (hKU (hPK h).2).2) hx.1 hx' hk hd hd' hsep ?_
  · intro p h w _ hdist
    apply hn p (hPK h)
    rw [mem_closedBall, dist_comm, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ← edist_dist]
    exact (edist_le_intrinsicEDist S p w).trans hdist.le
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hv.mem_nhds hx.2)] with y hy hy'
  have hb' := hbnd y ⟨hy,hy'⟩
  exact ⟨hb'.1,hb'.2.2.1.trans (mul_le_mul_of_nonneg_left (cappedRadius_le_cap hd.le S y)
    (by norm_num))⟩

end RemovableSingularityLean.IntrinsicFlux
