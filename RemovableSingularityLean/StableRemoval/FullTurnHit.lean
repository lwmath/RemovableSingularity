/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnTransport
import RemovableSingularityLean.IntrinsicFlux.FluxNearNormal
import RemovableSingularityLean.IntrinsicFlux.FluxNormalLine
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection to the sheet of a spherical return

§7. Work at the original variable curvature radius.
The uniqueness ball is centered intrinsically on the terminal sheet.
The distance bounds retain the actual displacement of the return,
including the case of a stationary orbit.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux RemovalCriteria
open scoped Real RealInnerProductSpace

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist

variable {S k : Set E3} {Φ : ℝ → E3 → E3} {N : E3 → E3} {x y z : E3}
    {l b ε : ℝ}

/-- The terminal curvature scale gives a compact intrinsic half ball
in the interior of the punctured chart. -/
theorem full_turn_terminal_ball (hp : proper_in S P₀) (hy : y ∈ S) (hr : ‖y‖ ≤ 1/4)
    (hd : l ≤ relativeCurvatureRadius S y) :
    let K := closure {q ∈ S | D S y q < E (l*‖y‖/2)}
    IsCompact K ∧ K ⊆ S ∩ closedBall (0 : E3) (1/2) := by
  intro K
  have hr' : 0 < ‖y‖ := norm_pos_iff.mpr (hp.1 hy).2
  have hc := ((le_div_iff₀ hr').mp hd).trans
    (cappedRadius_le_cap (by positivity : 0 ≤ ‖y‖/100) S y)
  let A := S ∩ (closedBall 0 (1/2) \ ball 0 (‖y‖/2))
  have hk : IsCompact A := hp.isCompact_inter_annulus (by positivity) (by norm_num)
  have hsub : K ⊆ A := by
    refine closure_minimal ?_ hk.isClosed
    rintro q ⟨hq,h⟩
    have hu := (edist_le_intrinsicEDist S y q).trans_lt h
    rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg,dist_eq_norm] at hu
    have hv := abs_le.mp (abs_norm_sub_norm_le y q)
    refine ⟨hq,mem_closedBall_zero_iff.mpr ?_,fun hq' => ?_⟩
    · linarith only [hv.1,hu,hc,hr]
    · linarith only [hv.2,hu,hc,hr',mem_ball_zero_iff.mp hq']
  exact ⟨hk.of_isClosed_subset isClosed_closure hsub,fun _ h => ⟨(hsub h).1,(hsub h).2.1⟩⟩

theorem full_turn_terminal_normal (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ p ∈ S, euclideanUnitNormal S p (N p))
    (hy : y ∈ S) (hr : ‖y‖ ≤ 1/4) (hl : 0 < l) (hd : l ≤ relativeCurvatureRadius S y)
    (hz : z ∈ S) (hb : b ∈ Ico (0:ℝ) (1/2)) (h : D S y z ≤ E (b*(l*‖y‖))) :
    ‖N y - N z‖ ≤ 2*b := by
  have hr' : 0 < ‖y‖ := norm_pos_iff.mpr (hp.1 hy).2
  have hscale := (le_div_iff₀ hr').mp hd
  obtain ⟨hk,hks⟩ := full_turn_terminal_ball hp hy hr hd
  let t := (D S y z).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have he : D S y z = E t := (ENNReal.ofReal_toReal
    (h.trans_lt ENNReal.ofReal_lt_top).ne).symm
  have hb' := hb.1
  rw [he,ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ b*(l*‖y‖))] at h
  have hlt : t < l*‖y‖/2 := by
    linarith only [h,mul_lt_mul_of_pos_right hb.2 (mul_pos hl hr')]
  have hA (p) (hp : p ∈ S) (hD : D S y p ≤ E (l*‖y‖/2)) :
      gapBaseCurvature S p ≤ 2/(l*‖y‖) := by
    refine (gapBaseCurvature_le_of_intrinsicEDist_le_half hs
      (by positivity : 0 < ‖y‖/100) hy hp (hD.trans
        (ENNReal.ofReal_le_ofReal (by linarith only [hscale])))).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hscale
  have hν (p) (hp : p ∈ S ∩ closedBall (0:E3) (1/2)) :
      ContinuousWithinAt N S p ∧ ∀ᶠ q in 𝓝[S] p, euclideanUnitNormal S q (N q) :=
    ⟨hc p hp.1, eventually_mem_nhdsWithin.mono hn⟩
  refine (flux_near_normal hs hy hz (by positivity) ht hlt he hk hks hA hν).trans ?_
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/(l*‖y‖))).trans_eq ?_
  rw [mul_comm b,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

private theorem full_turn_terminal_cosine (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ p ∈ S, euclideanUnitNormal S p (N p))
    (hx : x ∈ S) (hy : y ∈ S) (hr : ‖y‖ ≤ 1/4) (hl : 0 < l)
    (hd : l ≤ relativeCurvatureRadius S y) (hnxy : ‖N x - N y‖ ≤ 1/128)
    (hz : z ∈ S) (h : D S y z < E ((1/512)*(l*‖y‖))) :
    31/32 ≤ tangentCosine S (N x) z := by
  obtain ⟨g,hg,hmatch⟩ := flux_normal_chart hs hz (hc _ hz)
    (eventually_mem_nhdsWithin.mono hn)
  rw [tangentCosine_eq_local hs hz hg,← hmatch.self_of_nhdsWithin hz]
  have hzy := full_turn_terminal_normal hs hp hc hn hy hr hl hd hz
    ⟨by norm_num,by norm_num⟩ h.le
  have hu : ‖N x - N z‖ ≤ 1/64 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (N y) _).trans (by linarith only [hnxy,hzy])
  have hi := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [norm_sub_sq_real,(hn _ hx).1,(hn _ hz).1,real_inner_comm (N z) (N x)] at hi
  exact le_trans (by linarith only [hi]) (le_abs_self _)

/-- A signed height on the nearby terminal sheet. The bound by the
actual displacement is needed in the weighted angular integral. -/
theorem full_turn_hit (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ p ∈ S, euclideanUnitNormal S p (N p))
    (hx : x ∈ S) (hy : y ∈ S) (hr : ‖y‖ ≤ 1/4) (hl : 0 < l)
    (hd : l ≤ relativeCurvatureRadius S y) (hb : b ∈ Ioc (0:ℝ) (1/65536))
    (hxy : dist x y ≤ b*(l*‖y‖)) (hN : ‖N x - N y‖ ≤ b) :
    (∃ t : ℝ, x + t • N x ∈ S ∧ D S y (x + t • N x) ≤ E (8*dist x y) ∧
      |t| ≤ 9*dist x y ∧ ‖N x - N (x + t • N x)‖ ≤ 17*b ∧
      1/2 ≤ ⟪N (x + t • N x),N x⟫) ∧
    ∀ t u : ℝ, x+t • N x ∈ S → x+u • N x ∈ S →
      D S y (x+t • N x) < E (l*‖y‖/2048) →
      D S y (x+u • N x) < E (l*‖y‖/2048) → t = u := by
  have hr' : 0 < ‖y‖ := norm_pos_iff.mpr (hp.1 hy).2
  have hxy' : dist x y < ((1/512)*(l*‖y‖))/4 := by
    linarith only [hxy,mul_le_mul_of_nonneg_right hb.2 (mul_pos hl hr').le,mul_pos hl hr']
  obtain ⟨hk,hks⟩ := full_turn_terminal_ball hp hy hr hd
  obtain ⟨⟨t,ht,ht',ht''⟩,hu⟩ := flux_normal_line hs hy (hn x hx).1
    (by positivity : 0 < (1/512)*(l*‖y‖)) hk (hks.trans inter_subset_left)
    (fun z hz h => subset_closure ⟨hz,h.trans_le (ENNReal.ofReal_le_ofReal
      (by linarith only [mul_pos hl hr']))⟩)
    (fun z hz h => full_turn_terminal_cosine hs hp hc hn hx hy hr hl hd
      (by linarith only [hN,hb.2]) hz h) hxy'
  have hn' := full_turn_terminal_normal hs hp hc hn hy hr hl hd ht
    (show 8*b ∈ Ico (0:ℝ) (1/2) from ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
    (ht'.trans (ENNReal.ofReal_le_ofReal (by linarith only [hxy])))
  have hnx : ‖N x - N (x + t • N x)‖ ≤ 17*b :=
    (norm_sub_le_norm_sub_add_norm_sub _ (N y) _).trans (by linarith only [hn',hN])
  refine ⟨⟨t,ht,ht',ht'',hnx,?_⟩,?_⟩
  · have hi := pow_le_pow_left₀ (norm_nonneg _) (hnx.trans
      (by linarith only [hb.2] : 17*b ≤ 1)) 2
    rw [norm_sub_sq_real,(hn _ hx).1,(hn _ ht).1,real_inner_comm (N (x + t • N x)) (N x)] at hi
    linarith only [hi]
  · rwa [show l*‖y‖/2048 = 1/512*(l*‖y‖)/4 by ring]

end RemovableSingularityLean.StableRemoval
