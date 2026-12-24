/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCenters
public import RemovableSingularityLean.Foundations.Extension
import Mathlib.Tactic.Linarith

/-!
# A curvature radius from the shifted distance

§5. The scaled radius lies within half the capped curvature
radius. The ambient margin and properness keep the closure of each
intrinsic ball in a compact surface patch.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

theorem flux_curvature_radius {S U V P K : Set E3} {d k b : ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hd : 0 < d) (hd' : d ≤ 1) (hk : 0 < k)
    (hm : ∀ x ∈ S ∩ V, closedBall x d ⊆ K)
    (hb : ∀ x ∈ S ∩ V, fluxEnvelope S P d k x < ⊤ ∧
      k * R S d x / 20 ≤ fluxRadius S P d k x ∧ fluxRadius S P d k x ≤ 5 / 4 * R S d x)
    (hscale : b ∈ Ioc 0 (1 / 4)) :
    let ℓ := fun x => b * fluxRadius S P d k x
    (∀ x ∈ S ∩ V, ∀ y ∈ S ∩ V, edist (ℓ x) (ℓ y) ≤ D S x y) ∧
    ∀ x ∈ S ∩ V, 0 < ℓ x ∧ ℓ x ≤ 1 ∧ ℓ x ≤ R S d x / 2 ∧
      IsCompact (closure {y ∈ S | D S x y < E (ℓ x)}) ∧
      closure {y ∈ S | D S x y < E (ℓ x)} ⊆ S ∩ K ∧
      (∀ y ∈ S, D S x y ≤ E (ℓ x) → ℓ x * gapBaseCurvature S y ≤ 1) ∧
      ℓ x * sSup (gapBaseCurvature S '' {y ∈ S | D S x y < E (ℓ x)}) ≤ 1 := by
  intro ℓ
  constructor
  · intro x hx y hy
    refine le_trans ?_ (flux_radius_lipschitz (hb x hx).1 (hb y hy).1)
    unfold ℓ
    rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hscale.1]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (abs_nonneg _) (hscale.2.trans (by norm_num)))
  intro x hx
  obtain ⟨_,hlo,hup⟩ := hb x hx
  have hr := cappedRadius_pos hs hd hx.1
  have hspos := (div_pos (mul_pos hk hr) (by norm_num : (0 : ℝ) < 20)).trans_le hlo
  have hpos : 0 < ℓ x := mul_pos hscale.1 hspos
  have hhalf : ℓ x ≤ R S d x / 2 :=
    (mul_le_mul hscale.2 hup hspos.le (by norm_num)).trans (by linarith only [hr])
  have hcap := hhalf.trans ((half_le_self hr.le).trans (cappedRadius_le_cap hd.le S x))
  have hcompact := hp.isCompact_inter hK hKU
  have hsub : closure {y ∈ S | D S x y < E (ℓ x)} ⊆ S ∩ K := by
    refine closure_minimal ?_ hcompact.isClosed
    intro y hy
    refine ⟨hy.1, hm x hx ?_⟩
    rw [mem_closedBall,dist_comm,← ENNReal.ofReal_le_ofReal_iff hd.le,← edist_dist]
    exact (edist_le_intrinsicEDist S x y).trans (hy.2.le.trans (ENNReal.ofReal_le_ofReal hcap))
  have hcurv : ∀ y ∈ S, D S x y ≤ E (ℓ x) → ℓ x * gapBaseCurvature S y ≤ 1 := by
    intro y hy hdist
    have hc := gapBaseCurvature_le_of_intrinsicEDist_le_half hs hd hx.1 hy
      (hdist.trans (ENNReal.ofReal_le_ofReal hhalf))
    refine (mul_le_mul_of_nonneg_left hc hpos.le).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hr,one_mul]
    exact (le_div_iff₀ zero_lt_two).mp hhalf
  refine ⟨hpos,hcap.trans hd',hhalf,hcompact.of_isClosed_subset isClosed_closure hsub,hsub,hcurv,?_⟩
  apply (le_div_iff₀' hpos).mp
  have hx' : x ∈ {y ∈ S | D S x y < E (ℓ x)} :=
    ⟨hx.1,(intrinsicEDist_self hx.1).trans_lt (ENNReal.ofReal_pos.mpr hpos)⟩
  refine csSup_le ⟨_,x,hx',rfl⟩ ?_
  rintro _ ⟨y,hy,rfl⟩
  exact (le_div_iff₀' hpos).mpr (hcurv y hy.1 hy.2.le)

end RemovableSingularityLean.IntrinsicFlux
