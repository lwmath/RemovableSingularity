/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnGronwall
public import RemovableSingularityLean.StableRemoval.FullTurnDomain
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# An intrinsic neighborhood of uniform relative width

§7. The width is fixed before the energy parameter
and before the band. It controls points in the relative interior
of the flow band, which is sufficient for the cutoff on the
compact support of the original test.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped Real RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "T" => (2 * π)

variable {S k : Set E3} {N : E3 → E3} {Φ : ℝ → E3 → E3} {l b ε : ℝ} {x p : E3}

/-- Relative width in original intrinsic distance. -/
@[expose] noncomputable def fullTurnWidth (l b : ℝ) : ℝ :=
  (b*l/128) / Real.exp ((1+4/l)*T)

theorem full_turn_width_range (hl : l ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) (1/65536)) :
    fullTurnWidth l b ∈ Ioc (0:ℝ) (1/8) := by
  have hl' := hl.1
  have hb' := hb.1
  unfold fullTurnWidth
  refine ⟨by positivity,(div_le_iff₀ (Real.exp_pos _)).mpr ?_⟩
  have h := Real.one_le_exp (by positivity : 0 ≤ (1+4/l)*T)
  linarith only [h,mul_le_of_le_one_right hb'.le hl.2,hb.2]

private theorem full_turn_width_radius (hp : proper_in S P₀)
    (hl : l ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) (1/65536))
    (hx : x ∈ S) (hp' : p ∈ S) (hd : l ≤ relativeCurvatureRadius S x)
    (h : D S x p ≤ E (2*(b*l/128*‖x‖))) :
    ‖x‖/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 3*‖x‖/2 ∧ l/2 ≤ relativeCurvatureRadius S p := by
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr (hp.1 hx).2
  have hp₀ : 0 < ‖p‖ := norm_pos_iff.mpr (hp.1 hp').2
  have hl' := hl.1
  have hb' := hb.1
  have hu : 0 ≤ 2*(b*l/128*‖x‖) := by positivity
  have h₁ := (edist_le_intrinsicEDist _ _ _).trans h
  have h₂ := (initial_radius_lipschitz hp hx hp').trans h
  rw [edist_dist,dist_eq_norm,ENNReal.ofReal_le_ofReal_iff hu] at h₁
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff hu] at h₂
  have h₃ := abs_le.mp ((abs_norm_sub_norm_le x p).trans h₁)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb'.le hl.2) hx₀.le
  have h₅ := mul_le_mul_of_nonneg_right hb.2 hx₀.le
  have h₆ : ‖p‖ ≤ 3*‖x‖/2 := by linarith only [h₃.1,h₄,h₅,hx₀]
  refine ⟨by linarith only [h₃.2,h₄,h₅,hx₀],h₆,(le_div_iff₀ hp₀).mpr ?_⟩
  linarith only [(abs_le.mp h₂).2,(le_div_iff₀ hx₀).mp hd,
    mul_le_mul_of_nonneg_left h₆ hl'.le,mul_le_mul_of_nonneg_right hb.2 (mul_pos hl' hx₀).le,
    mul_pos hl' hx₀]

/-- Points in the relative interior of the band within the stated
intrinsic radius satisfy all endpoint conditions on a neighborhood. -/
theorem full_turn_width (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (hks : k ⊆ S) (hφ : Continuous (Function.uncurry Φ)) (h0 : Φ 0 = id)
    (hm : ∀ p ∈ k, ∀ t, Φ t p ∈ k ∧ ‖Φ t p‖ = ‖p‖ ∧
      HasDerivAt (fun s => Φ s p) (tubeCross (N (Φ t p)) (Φ t p)) t)
    (hl : l ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) (1/65536))
    (hε : ε ≤ b*l/128) (hx : x ∈ fullTurnGood S k Φ T l ε) (hr : ‖x‖ ≤ 1/8)
    (hp' : p ∈ S) (hk : k ∈ 𝓝[S] p) (h : D S x p < E (fullTurnWidth l b * ‖x‖)) :
    p ∈ fullTurnDomain S (Φ T) N (l/2) b := by
  have h₀ := hks hx.1
  have hr₀ : 0 < ‖x‖ := norm_pos_iff.mpr (hp.1 h₀).2
  have hT : 0 ≤ T := mul_nonneg zero_le_two Real.pi_pos.le
  have hl' := hl.1
  have hb' := hb.1
  let d := fullTurnWidth l b * ‖x‖
  let A := b*l/128 * ‖x‖
  have hd : 0 ≤ d := mul_nonneg (full_turn_width_range hl hb).1.le hr₀.le
  have he : d * Real.exp ((1+4/l)*T) = A := by
    unfold d fullTurnWidth A
    rw [mul_right_comm,div_mul_cancel₀ _ (Real.exp_pos _).ne']
  have hsml : 2*(d * Real.exp ((1+4/l)*T)) < l*‖x‖/1024 := by
    rw [he]
    unfold A
    linarith only [mul_le_mul_of_nonneg_right hb.2 (mul_pos hl' hr₀).le,mul_pos hl' hr₀]
  obtain ⟨_,_,_,_,hN,hdx⟩ := full_turn_orbit (X := fun t => Φ t x) hs hc hn
    (hφ.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun s _ => hks (hm x hx.1 s).1) (fun s _ => (hm x hx.1 s).2.2)
  simp only [h0,id_eq] at hN hdx
  change ‖Φ T x - x‖ ≤ 6*‖x‖*fullTurnCost S Φ T x at hdx
  change ‖N (Φ T x) - N x‖ ≤ fullTurnCost S Φ T x at hN
  have hclose : fullTurnCost S Φ T x ≤ b*l/128 := hx.2.1.le.trans hε
  refine ⟨hp',?_⟩
  filter_upwards [hk,(mass_distance_continuous hs x p hp').eventually (gt_mem_nhds h)]
    with z hz hz'
  have hg := full_turn_gronwall (X := fun t => Φ t x) (Y := fun t => Φ t z)
    hs hp hc hn (hr.trans (by norm_num)) hl'
    (fun t => ⟨hks (hm x hx.1 t).1,(hm x hx.1 t).2⟩)
    (fun t => ⟨hks (hm z hz t).1,(hm z hz t).2.2⟩) hx.2.2 hd
    (by simpa only [h0,id_eq] using hz'.le) hsml
  rw [he] at hg
  have hu (t) (ht : t ∈ Icc 0 T) :=
    full_turn_width_radius hp hl hb (hks (hm x hx.1 t).1) (hks (hm z hz t).1)
      (hx.2.2 t ht) (by rw [(hm x hx.1 t).2.1]; exact (hg t ht).1)
  have hv (t) (ht : t ∈ Icc 0 T) : ‖N (Φ t x) - N (Φ t z)‖ ≤ b/32 := by
    rw [← mul_le_mul_iff_left₀ hr₀]
    refine (hg t ht).2.2.trans_eq ?_
    unfold A
    field_simp
    norm_num
  have hinit := hu 0 (left_mem_Icc.mpr hT)
  have hend := hu T (right_mem_Icc.mpr hT)
  have hn₀ := hv 0 (left_mem_Icc.mpr hT)
  have hn₁ := hv T (right_mem_Icc.mpr hT)
  have hd₀ := (hg 0 (left_mem_Icc.mpr hT)).2.1
  have hd₁ := (hg T (right_mem_Icc.mpr hT)).2.1
  simp only [h0,id_eq] at hinit hn₀ hd₀
  refine ⟨hks (hm z hz T).1,(hm z hz T).2.1,by linarith only [hinit.2.1,hr],
    hinit.2.2,hend.2.2,?_,?_⟩
  · rw [dist_eq_norm,norm_sub_rev]
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (Φ T z) (Φ T x) z
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (Φ T x) x z
    rw [norm_sub_rev (Φ T z) (Φ T x)] at h₁
    unfold A at hd₀ hd₁
    linarith only [h₁,h₂,hd₀,hd₁,hdx,mul_le_mul_of_nonneg_left hclose hr₀.le,
      mul_le_mul_of_nonneg_left hinit.1 (mul_pos hb' hl').le,mul_pos (mul_pos hb' hl') hr₀]
  rw [norm_sub_rev]
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (N (Φ T z)) (N (Φ T x)) (N z)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (N (Φ T x)) (N x) (N z)
  rw [norm_sub_rev (N (Φ T z)) (N (Φ T x))] at h₁
  linarith only [h₁,h₂,hn₀,hn₁,hN,hclose,mul_le_of_le_one_right hb'.le hl.2,hb']

end RemovableSingularityLean.StableRemoval
