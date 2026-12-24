/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCenters
public import RemovableSingularityLean.IntrinsicFlux.FluxCore
public import RemovableSingularityLean.IntrinsicFlux.FluxFourfold
public import RemovableSingularityLean.IntrinsicFlux.FluxSegment
import Mathlib.Tactic.Linarith

/-!
# Shifted intrinsic cells on a stationary patch

§5 and the pointwise estimate in §5. The upper bound
on the relative scale k is fixed before the stationary surface and the windows. The
two compact enlargements only need the specified ambient d-margins.
The uniqueness assertion here concerns only the center of the core.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open scoped RealInnerProductSpace
local notation "B" => Metric.ball (0 : E3) 1

open Metric

theorem flux_window {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ k₀ < 1 / 10 ∧ ∀ {k : ℝ}, 0 < k → k ≤ k₀ → ∀ {S U V K L : Set E3} {d : ℝ},
      embedded_surface S → FluxPatchStationary F S → proper_in S U →
      IsCompact K → K ⊆ U ∩ ball (0 : E3) (1 / 4) → IsCompact L → L ⊆ U →
      0 < d → d ≤ 1 / 8 →
      (∀ x ∈ S ∩ V, closedBall x d ⊆ K) → (∀ p ∈ S ∩ K, closedBall p d ⊆ L) →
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
        ∀ x ∈ S ∩ V, ∀ y ∈ S ∩ V,
          edist (fluxRadius S P d k x) (fluxRadius S P d k y) ≤ D S x y := by
  obtain ⟨k₀,hk₀,hk₀',hfour⟩ := flux_fourfold hl hb hh hf hell
  refine ⟨k₀,hk₀,hk₀',?_⟩
  intro k hk hkk S U V K L d hs hstat hprop hK hKU hL hLU hd hd' hm hn
  have hball {x y : E3} (h : D S x y ≤ E d) : y ∈ closedBall x d := by
    have hb' := (edist_le_intrinsicEDist S x y).trans h
    rwa [mem_closedBall, dist_comm, ← ENNReal.ofReal_le_ofReal_iff hd.le, ← edist_dist]
  obtain ⟨P,hP,hPK,he,hsep,hb'⟩ := flux_centers hs
    (hprop.isCompact_inter hK (hKU.trans inter_subset_left)) inter_subset_left hd hk (hkk.trans_lt hk₀')
  have hPS := hPK.trans inter_subset_left
  have hfull (p) (hp : p ∈ P) := hfour hs hstat (hPS hp)
    (mem_ball_zero_iff.mp (hKU (hPK hp).2).2) (hprop.isCompact_inter hL hLU)
    inter_subset_left (fun x hx h => ⟨hx,hn p (hPK hp) (hball h)⟩) hd hd' (he p hp)
  have hcurv (p) (hp : p ∈ P) (x) (hx : x ∈ S) (h : D S p x ≤ E (4 * (k * R S d p))) :=
    hfull p hp x hx (h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hkk (cappedRadius_pos hs hd (hPS hp)).le) (by norm_num))))
  have hc (x) (hx : x ∈ S ∩ V) := hb' x hx.1 (fun z hz h => ⟨hz,hm x hx (hball h.le)⟩)
  refine ⟨P,hP,hPK,flux_ball_disjoint hs hPS hd hk hsep,hsep,hcurv,?_,hc,?_⟩
  · intro p hp x hx h
    apply flux_core_inverse hs hPS hd hk hsep hp h hd
    have hr := mul_pos hk (cappedRadius_pos hs hd (hPS hp))
    exact (hcurv p hp x hx (h.trans (ENNReal.ofReal_le_ofReal (by linarith only [hr])))).1
  · exact fun x hx y hy => flux_radius_lipschitz (hc x hx).1 (hc y hy).1

end RemovableSingularityLean.IntrinsicFlux
