/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalBall
import RemovableSingularityLean.IntrinsicFlux.FluxNearNormal
import RemovableSingularityLean.IntrinsicFlux.FluxUnitChord
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.NormNum

/-!
# A short connection on the terminal sheet

§5. Restrict to an intermediate radius so that the
curvature on its closed ball is bounded by the supremum on the
given open ball. The chord of a minimizing segment differs from
its tangent by at most this curvature times the squared length.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped RealInnerProductSpace

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist

theorem flux_height_connection {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ z in 𝓝[S] x, euclideanUnitNormal S z (ν z))
    {y q : E3} (hy : y ∈ S ∩ V) (hq : q ∈ S) {a R : ℝ}
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hR : 0 ≤ R) (hlt : R < a * fluxRadius S P d k y)
    (hnear : D S y q ≤ E R) :
    let B := fluxCurvatureStar S (fluxRadius S P d k) a y
    ‖ν q - ν y‖ ≤ R * B ∧ |⟪q-y,ν y⟫| ≤ R^2 * B := by
  intro B
  obtain ⟨_,_,_,_,_,_,_,_,_,hrad,_⟩ := hsel
  obtain ⟨hpos,_,_,hk,hS,hA,_⟩ := (hrad a ha).2 y hy
  let L := a * fluxRadius S P d k y
  obtain ⟨r,hr,hr'⟩ := exists_between hlt
  have hr0 := hR.trans hr.le
  have hsub : closure {z ∈ S | D S y z < E r} ⊆ closure {z ∈ S | D S y z < E L} :=
    closure_mono fun _ h => ⟨h.1,h.2.trans_le (ENNReal.ofReal_le_ofReal hr'.le)⟩
  have hk' := hk.of_isClosed_subset isClosed_closure hsub
  have hsub' : closure {z ∈ S | D S y z < E r} ⊆ S ∩ closedBall (0 : E3) (1/2) := by
    intro z hz
    obtain ⟨hzS,hzK⟩ := hS (hsub hz)
    exact ⟨hzS,ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1/2) (hK hzK))⟩
  have hb (z) (hz : z ∈ S) (hd : D S y z ≤ E r) : gapBaseCurvature S z ≤ B := by
    have hl := hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).mpr hr')
    refine le_csSup ⟨1/L,?_⟩ ⟨z,⟨hz,hl⟩,rfl⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (le_div_iff₀' hpos).mpr (hA w hw.1 hw.2.le)
  have hy0 : D S y y < E r := (intrinsicEDist_self hy.1).trans_lt
    (ENNReal.ofReal_pos.mpr (hR.trans_lt hr))
  have hB := (gapBaseCurvature_nonneg S y).trans (hb y hy.1 hy0.le)
  let t := (D S y q).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have he : D S y q = E t := (ENNReal.ofReal_toReal (hnear.trans_lt ENNReal.ofReal_lt_top).ne).symm
  have htR := (ENNReal.ofReal_le_ofReal_iff hR).mp (he.symm.trans_le hnear)
  have htr := htR.trans_lt hr
  constructor
  · rw [norm_sub_rev,mul_comm]
    exact (flux_near_normal hs hy.1 hq hB ht htr he hk' hsub' hb hν).trans
      (mul_le_mul_of_nonneg_left htR hB)
  obtain ⟨γ,W,h0,hq',hu⟩ := flux_min_segment hs hy.1 hq ht htr he hk' (hsub'.trans inter_subset_left)
  have hz := left_mem_Icc.mpr ht
  have hh := flux_flow_chord hs hB hz (fun s h => (hu s h).1)
    (fun s h => hb _ (hu s h).1.1 ((hu s h).2.1.trans_le
      (ENNReal.ofReal_le_ofReal (h.2.trans htr.le))))
  rw [h0,hq',sub_zero] at hh
  have hn := hν y (hsub' (subset_closure ⟨hy.1,hy0⟩))
  obtain ⟨g,hg,hmatch⟩ := flux_normal_chart hs hy.1 hn.1 hn.2
  have ho : ⟪W 0,ν y⟫ = 0 := by
    rw [real_inner_comm,hmatch.self_of_nhdsWithin hy.1,← h0]
    exact (flux_unit_normal hs (by rwa [h0]) (hu 0 hz).1 (hu 0 hz).2.2).1
  have hp := abs_real_inner_le_norm (q-y-t • W 0) (ν y)
  rw [inner_sub_left,real_inner_smul_left,ho,mul_zero,sub_zero,
    (hn.2.self_of_nhdsWithin hy.1).1,mul_one] at hp
  exact hp.trans (hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htR 2) hB).trans_eq
    (mul_comm _ _)))

end RemovableSingularityLean.IntrinsicFlux
