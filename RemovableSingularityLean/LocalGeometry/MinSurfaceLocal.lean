/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinInterior
public import RemovableSingularityLean.LocalGeometry.MinDistanceSubpath
import Mathlib.Tactic.Linarith

/-!
# A minimizing path in a local chart

§2. Work around an arbitrary time of a given ambient minimizer.
The chart only has to contain a relative neighborhood of that point.
The time window may be one-sided at either endpoint.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature
open scoped ENNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {u : Plane → ℝ} {U K : Set Plane} {X : Plane → Space} {S : Set Space}
    {γ : ℝ → Space} {R T t : ℝ}

/-- Lift the entire given minimizing arc when the chart contains a
closed ball of strictly larger radius in a compact chart subset. -/
theorem lift_minimizing_path (h : IsMetricGraph u U X S)
    (hk : IsCompact K) (hKU : K ⊆ U)
    (hi : ∀ q ∈ S, intrinsicEDist S (γ 0) q ≤ ENNReal.ofReal R → q ∈ X '' K)
    (ht : 0 < T) (hlt : T < R) (hm : MapsTo γ (Icc 0 T) S)
    (hl : LipschitzOnWith 1 γ (Icc 0 T))
    (he : intrinsicEDist S (γ 0) (γ T) = ENNReal.ofReal T) :
    ∃ (x y : Plane) (z : ℝ → Plane × Plane), IsUnitGraphRay u U x y T z ∧
      ∀ s ∈ Icc 0 T, X (z s).1 = γ s := by
  have hf (s : ℝ) (hs : s ∈ Icc 0 T) : γ s ∈ X '' K := by
    apply hi _ (hm hs)
    have hpre := intrinsicEDist_interval_le hm hl le_rfl hs.1 hs.2
    rw [sub_zero] at hpre
    exact hpre.trans (ENNReal.ofReal_le_ofReal (hs.2.trans hlt.le))
  choose! c hc hc' using hf
  have h0 := hc' 0 (left_mem_Icc.mpr ht.le)
  have h1 := hc' T (right_mem_Icc.mpr ht.le)
  have hb : GraphBallInside X S (c 0) R K := by
    intro q hq h'
    rw [h0] at h'
    exact hi _ hq h'
  have hl' : LipschitzOnWith 1 (X ∘ c) (Icc 0 T) := by
    intro a ha b hb
    simpa only [Function.comp_apply, hc' a ha, hc' b hb] using hl ha hb
  rw [← h0, ← h1] at he
  obtain ⟨z, hz, heq⟩ := h.minimizer_is_geodesic (by simp) (hKU (hc _ (left_mem_Icc.mpr ht.le)))
    hk hKU hb ht hlt rfl (rfl : c T = c T) (fun _ hs => hc _ hs) hl' he
  refine ⟨_, _, z, ⟨hz.1, hz.2.1, hz.2.2.1, fun _ hs => hKU (hz.2.2.2.1 _ hs),
    hz.2.2.2.2⟩, fun s hs => ?_⟩
  rw [heq _ hs, hc' _ hs]

/-- Every minimizing path of positive duration is locally a graph
geodesic in any relative chart about the point in question. -/
theorem IsMetricGraph.local_geodesic_of_minimizer (h : IsMetricGraph u U X S)
    (hT : 0 < T) (hm : MapsTo γ (Icc 0 T) S) (hl : LipschitzOnWith 1 γ (Icc 0 T))
    (he : intrinsicEDist S (γ 0) (γ T) = ENNReal.ofReal T)
    (ht : t ∈ Icc 0 T) (hn : X '' U ∈ 𝓝[S] (γ t)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧ Icc a b ∈ 𝓝[Icc 0 T] t ∧
      ∃ (x y : Plane) (z : ℝ → Plane × Plane), IsUnitGraphRay u U x y (b - a) z ∧
        ∀ s ∈ Icc 0 (b - a), X (z s).1 = γ (a + s) := by
  obtain ⟨p, hp, hp'⟩ := mem_of_mem_nhdsWithin (hm ht) hn
  obtain ⟨R, hr, K, hk, hKU, hi⟩ := h.exists_graphBallInside hp (hp'.symm ▸ hn)
  let a := max 0 (t - R / 4)
  let b := min T (t + R / 4)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : b ≤ T := min_le_left _ _
  have hat : a ≤ t := max_le ht.1 (by linarith)
  have hta : t - R / 4 ≤ a := le_max_right _ _
  have hbt : b ≤ t + R / 4 := min_le_right _ _
  have hab : a < b := by
    apply max_lt
    · exact lt_min hT (by linarith [ht.1])
    · exact lt_min (by linarith [ht.2]) (by linarith)
  have hn' : Icc a b ∈ 𝓝[Icc 0 T] t := by
    have hoo : Ioo (t - R / 4) (t + R / 4) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hoo] with s hs h'
    exact ⟨max_le hs.1 h'.1.le, le_min hs.2 h'.2.le⟩
  have hshift : MapsTo (fun s => a + s) (Icc 0 (b - a)) (Icc 0 T) := by
    intro s hs
    exact ⟨add_nonneg ha hs.1, (add_le_add_right hs.2 a).trans (by rwa [add_sub_cancel])⟩
  have hl' := hl.comp (isometry_add_left a).lipschitzWith.lipschitzOnWith hshift
  rw [one_mul] at hl'
  refine ⟨a, b, ha, hab, hb, hn', lift_minimizing_path h hk hKU (R := 3 * R / 4)
    ?_ (sub_pos.mpr hab) (by linarith) (hm.comp hshift) hl' ?_⟩
  · intro q hq hsmall
    simp only [add_zero] at hsmall
    apply hi _ hq
    rw [hp']
    have hpre := intrinsicEDist_interval_le hm hl ha hat ht.2
    rw [intrinsicEDist_comm] at hpre
    refine (intrinsicEDist_triangle S (γ t) (γ a) q).trans ((add_le_add hpre hsmall).trans ?_)
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hat) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · simpa only [Function.comp_apply, add_zero, add_sub_cancel] using
      intrinsicEDist_interval_eq hm hl he ha hab.le hb

end RemovableSingularityLean.LocalGeometry
