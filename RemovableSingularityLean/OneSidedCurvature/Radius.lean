/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith

/-!
# The capped curvature radius

§4. Take the intrinsic distance on the surface using Euclidean
lengths of continuous paths. Distances between different components stay
infinite throughout the infimum. The finite cap permits a real-valued radius.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria
open scoped ENNReal NNReal

variable {S : Set E3} {x y z : E3} {d : ℝ}

/-- Intrinsic distance on the surface. The variation of a path on the unit
interval is its length, possibly infinite. -/
@[expose] noncomputable def intrinsicEDist (S : Set E3) (x y : E3) : ℝ≥0∞ :=
  ⨅ (γ : Path x y) (_ : range γ ⊆ S), eVariationOn γ.extend (Icc 0 1)

theorem intrinsicEDist_eq_top_of_not_joinedIn (h : ¬JoinedIn S x y) :
    intrinsicEDist S x y = ⊤ := by
  refine top_unique (le_iInf₂ fun γ hγ => ?_)
  exact (h ⟨γ, fun t => hγ (mem_range_self t)⟩).elim

theorem intrinsicEDist_self (hx : x ∈ S) : intrinsicEDist S x x = 0 := by
  have hr : range (Path.refl x) ⊆ S := by
    rw [Path.refl_range]
    exact singleton_subset_iff.mpr hx
  refine nonpos_iff_eq_zero.mp (iInf₂_le_of_le (Path.refl x) hr ?_)
  rw [Path.refl_extend]
  exact ((eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ => edist_self x).le

theorem edist_le_intrinsicEDist (S : Set E3) (x y : E3) :
    edist x y ≤ intrinsicEDist S x y := by
  refine le_iInf₂ fun γ _ => ?_
  simpa only [Path.extend_zero, Path.extend_one] using
    eVariationOn.edist_le γ.extend (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

private theorem intrinsicEDist_reverse (S : Set E3) (x y : E3) :
    intrinsicEDist S y x ≤ intrinsicEDist S x y := by
  refine le_iInf₂ fun γ hγ => iInf₂_le_of_le γ.symm (by rwa [Path.symm_range]) ?_
  rw [Path.extend_symm]
  exact eVariationOn.comp_le_of_antitoneOn γ.extend (fun t => 1 - t)
    (fun _ _ _ _ h => sub_le_sub_left h 1)
    (fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)

theorem intrinsicEDist_comm (S : Set E3) (x y : E3) :
    intrinsicEDist S x y = intrinsicEDist S y x :=
  le_antisymm (intrinsicEDist_reverse S y x) (intrinsicEDist_reverse S x y)

theorem intrinsicEDist_triangle (S : Set E3) (x y z : E3) :
    intrinsicEDist S x z ≤ intrinsicEDist S x y + intrinsicEDist S y z := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun γ hγ η hη => iInf₂_le_of_le (γ.trans η) ?_ ?_
  · rw [Path.trans_range]
    exact union_subset hγ hη
  have hsplit := eVariationOn.Icc_add_Icc (γ.trans η).extend
    (half_pos (zero_lt_one : (0 : ℝ) < 1)).le (half_lt_self zero_lt_one).le (mem_univ _)
  simp only [univ_inter] at hsplit
  rw [← hsplit]
  refine add_le_add ?_ ?_
  · refine (eVariationOn.congr (s := Icc 0 (1 / 2)) (g := γ.extend ∘ (fun t => 2 * t))
      (fun _ ht => γ.extend_trans_of_le_half η ht.2)).trans_le ?_
    exact eVariationOn.comp_le_of_monotoneOn γ.extend (fun t => 2 * t)
      (fun _ _ _ _ h => mul_le_mul_of_nonneg_left h zero_le_two)
      (fun t ht => ⟨mul_nonneg zero_le_two ht.1, by linarith only [ht.2]⟩)
  · refine (eVariationOn.congr (s := Icc (1 / 2) 1) (g := η.extend ∘ (fun t => 2 * t - 1))
      (fun _ ht => γ.extend_trans_of_half_le η ht.1)).trans_le ?_
    exact eVariationOn.comp_le_of_monotoneOn η.extend (fun t => 2 * t - 1)
      (fun _ _ _ _ h => sub_le_sub_right (mul_le_mul_of_nonneg_left h zero_le_two) 1)
      (fun t ht => ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)

/-- A lift in the surface with speed bounded by `K` stays within intrinsic
distance `K * t` of its starting point. -/
theorem intrinsicEDist_le_of_lipschitzOnWith {γ : ℝ → E3} {t : ℝ} {K : ℝ≥0}
    (ht : 0 ≤ t) (hγ : MapsTo γ (Icc 0 t) S) (hlip : LipschitzOnWith K γ (Icc 0 t)) :
    intrinsicEDist S (γ 0) (γ t) ≤ ENNReal.ofReal (K * t) := by
  let f : ℝ → ℝ := fun s => t * s
  have hm : MapsTo f (Icc 0 1) (Icc 0 t) :=
    fun _ hs => ⟨mul_nonneg ht hs.1, mul_le_of_le_one_right ht hs.2⟩
  have hc : ContinuousOn (γ ∘ f) (Icc 0 1) :=
    hlip.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hm
  let p := Path.ofLine hc (show (γ ∘ f) 0 = γ 0 by simp only [Function.comp_apply, f, mul_zero])
    (show (γ ∘ f) 1 = γ t by simp only [Function.comp_apply, f, mul_one])
  have hp : range p ⊆ S := by
    rintro _ ⟨s, rfl⟩
    exact hγ (hm s.property)
  refine iInf₂_le_of_le p hp ?_
  have he : EqOn p.extend (γ ∘ f) (Icc 0 1) := fun _ hs => p.extend_apply hs
  rw [eVariationOn.congr he]
  refine (eVariationOn.comp_le_of_monotoneOn γ f
    (fun _ _ _ _ h => mul_le_mul_of_nonneg_left h ht) hm).trans ?_
  have hb := hlip.comp_eVariationOn_le (show MapsTo id (Icc 0 t) (Icc 0 t) from fun _ h => h)
  rw [eVariationOn_id_Icc, sub_zero, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg] at hb
  exact hb

local notation "κ" => gapBaseCurvature S

/-- The radius `d₀(x)` of §4, with fixed positive cap `d`. -/
@[expose] noncomputable def cappedRadius (S : Set E3) (d : ℝ) (x : E3) : ℝ :=
  (min (ENNReal.ofReal d) (⨅ z ∈ S, intrinsicEDist S x z +
    ENNReal.ofReal (1 / (1 + gapBaseCurvature S z)))).toReal

theorem ofReal_cappedRadius (S : Set E3) (d : ℝ) (x : E3) :
    ENNReal.ofReal (cappedRadius S d x) =
      min (ENNReal.ofReal d) (⨅ z ∈ S, intrinsicEDist S x z +
        ENNReal.ofReal (1 / (1 + gapBaseCurvature S z))) :=
  ENNReal.ofReal_toReal (ne_of_lt (min_lt_of_left_lt ENNReal.ofReal_lt_top))

theorem cappedRadius_le_cap (hd : 0 ≤ d) (S : Set E3) (x : E3) :
    cappedRadius S d x ≤ d := by
  rw [← ENNReal.ofReal_le_ofReal_iff hd, ofReal_cappedRadius]
  exact min_le_left _ _

theorem ofReal_cappedRadius_le (hz : z ∈ S) (d : ℝ) (x : E3) :
    ENNReal.ofReal (cappedRadius S d x) ≤
      intrinsicEDist S x z + ENNReal.ofReal (1 / (1 + κ z)) := by
  rw [ofReal_cappedRadius]
  exact (min_le_right _ _).trans (iInf₂_le z hz)

private theorem denom_pos (S : Set E3) (x : E3) : 0 < 1 + gapBaseCurvature S x :=
  add_pos_of_pos_of_nonneg zero_lt_one (gapBaseCurvature_nonneg S x)

theorem cappedRadius_le_reciprocal (hx : x ∈ S) (d : ℝ) :
    cappedRadius S d x ≤ 1 / (1 + κ x) := by
  have h := ofReal_cappedRadius_le hx d x
  rw [intrinsicEDist_self hx, zero_add] at h
  exact (ENNReal.ofReal_le_ofReal_iff (one_div_pos.mpr (denom_pos S x)).le).mp h

/-- Local continuity of the second fundamental form gives a uniform lower
bound for nearby terms. For all other points the ambient distance suffices. -/
theorem cappedRadius_pos (hs : embedded_surface S) (hd : 0 < d) (hx : x ∈ S) :
    0 < cappedRadius S d x := by
  obtain ⟨δ, hδ, hbound⟩ :=
    continuousWithinAt_iff.mp (continuousOn_gapBaseCurvature hs x hx) 1 zero_lt_one
  have hden := add_pos (denom_pos S x) zero_lt_one
  apply ENNReal.ofReal_pos.mp
  rw [ofReal_cappedRadius, lt_min_iff]
  refine ⟨ENNReal.ofReal_pos.mpr hd,
    (ENNReal.ofReal_pos.mpr (lt_min hδ (one_div_pos.mpr hden))).trans_le ?_⟩
  refine le_iInf₂ fun z hz => ?_
  rcases lt_or_ge (dist z x) δ with hnear | hfar
  · have hb := hbound hz hnear
    rw [Real.dist_eq] at hb
    have hle : 1 + κ z ≤ 1 + κ x + 1 := by linarith only [(abs_lt.mp hb).2]
    exact (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans
      (one_div_le_one_div_of_le (denom_pos S z) hle))).trans (le_add_of_nonneg_left bot_le)
  · have he := edist_le_intrinsicEDist S x z
    rw [edist_dist, dist_comm x z] at he
    exact ((ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans hfar)).trans he).trans
      (le_add_of_nonneg_right bot_le)

private theorem ofReal_cappedRadius_le_add (S : Set E3) (d : ℝ) (x y : E3) :
    ENNReal.ofReal (cappedRadius S d x) ≤
      intrinsicEDist S x y + ENNReal.ofReal (cappedRadius S d y) := by
  rw [ofReal_cappedRadius S d y, add_min, ENNReal.add_iInf₂]
  refine le_min ?_ (le_iInf₂ fun z hz => ?_)
  · rw [ofReal_cappedRadius]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left bot_le)
  · rw [← add_assoc]
    exact (ofReal_cappedRadius_le hz d x).trans
      (add_le_add_left (intrinsicEDist_triangle S x y z) _)

/-- The intrinsic Lipschitz bound, including pairs on different components. -/
theorem edist_cappedRadius_le (S : Set E3) (d : ℝ) (x y : E3) :
    edist (cappedRadius S d x) (cappedRadius S d y) ≤ intrinsicEDist S x y := by
  have hnonneg (z : E3) : 0 ≤ cappedRadius S d z := ENNReal.toReal_nonneg
  rw [edist_dist, Real.dist_eq, abs_eq_max_neg, neg_sub, ENNReal.ofReal_max,
    ENNReal.ofReal_sub _ (hnonneg y), ENNReal.ofReal_sub _ (hnonneg x)]
  refine max_le (tsub_le_iff_right.mpr (ofReal_cappedRadius_le_add S d x y)) ?_
  rw [intrinsicEDist_comm]
  exact tsub_le_iff_right.mpr (ofReal_cappedRadius_le_add S d y x)

/-- The curvature bound holds even on the closed intrinsic half ball. -/
theorem gapBaseCurvature_le_of_intrinsicEDist_le_half (hs : embedded_surface S)
    (hd : 0 < d) (hx : x ∈ S) (hy : y ∈ S)
    (h : intrinsicEDist S x y ≤ ENNReal.ofReal (cappedRadius S d x / 2)) :
    κ y ≤ 2 / cappedRadius S d x := by
  have hr := cappedRadius_pos hs hd hx
  have hden := denom_pos S y
  have hb := (ofReal_cappedRadius_le hy d x).trans (add_le_add_left h _)
  have hhalf := (half_pos hr).le
  have hk := (one_div_pos.mpr hden).le
  rw [← ENNReal.ofReal_add hhalf hk, ENNReal.ofReal_le_ofReal_iff (add_nonneg hhalf hk)] at hb
  have hrecip : cappedRadius S d x / 2 ≤ 1 / (1 + κ y) := by linarith only [hb]
  apply (le_div_iff₀ hr).mpr
  linarith only [(le_div_iff₀ hden).mp hrecip, hr]

end RemovableSingularityLean.OneSidedCurvature
