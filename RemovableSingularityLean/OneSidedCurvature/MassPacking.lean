/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import RemovableSingularityLean.FiniteGenus.NormalCharts
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.NormNum

/-!
# Intrinsic packing on a compact part of the surface

§4. Short line segments in the domain of a normal chart lift to
short paths on the surface. Thus intrinsic balls are relative neighborhoods,
and a finite cover by balls of half the separation bounds the packing.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology FiniteGenus
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- An intrinsic ball about a point contains a relative neighborhood of that point. -/
theorem mass_intrinsic_near {S : Set E3} {x : E3} {t : ℝ} (hs : embedded_surface S)
    (hx : x ∈ S) (ht : 0 < t) :
    ∀ᶠ y in 𝓝[S] x, intrinsicEDist S x y < ENNReal.ofReal t := by
  obtain ⟨_, φ, _, h₀, hc, hm, ⟨Q, _, he⟩, _⟩ := exists_normal_chart hs hx
  obtain ⟨L, U, hU, hL⟩ :=
    (hc.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
  have hN : U ∩ φ ⁻¹' S ∈ 𝓝 (0 : Plane) := inter_mem hU hm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hsmall : ∀ᶠ a : Plane in 𝓝 0, (L : ℝ) * dist 0 a < t := by
    have h : ContinuousAt (fun a : Plane => (L : ℝ) * dist 0 a) 0 :=
      continuousAt_const.mul (continuousAt_const.dist continuousAt_id)
    exact h.eventually (gt_mem_nhds (by simpa only [dist_self, mul_zero] using ht))
  have hpath : ∀ᶠ a : Plane in 𝓝 0, intrinsicEDist S x (φ a) < ENNReal.ofReal t := by
    filter_upwards [ball_mem_nhds (0 : Plane) hr, hsmall] with a ha h
    let γ : ℝ → Plane := AffineMap.lineMap 0 a
    have hγ : MapsTo γ (Icc 0 1) (U ∩ φ ⁻¹' S) :=
      ((convex_ball _ _).mapsTo_lineMap (mem_ball_self hr) ha).mono_right hball
    have hlip : LipschitzWith (nndist 0 a) γ := lipschitzWith_lineMap _ _
    have hd := intrinsicEDist_le_of_lipschitzOnWith zero_le_one
      (show MapsTo (φ ∘ γ) (Icc 0 1) S from fun _ hu => (hγ hu).2)
      (hL.comp hlip.lipschitzOnWith fun _ hu => (hγ hu).1)
    simp only [Function.comp_apply, γ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
      h₀, NNReal.coe_mul, coe_nndist, mul_one] at hd
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ht).mpr h)
  have hQ : Tendsto (fun y => Q (y - x)) (𝓝 x) (𝓝 0) := by
    have h : Continuous (fun y => Q (y - x)) :=
      Q.continuous.comp (continuous_id.sub continuous_const)
    simpa only [sub_self, map_zero] using h.tendsto x
  filter_upwards [eventually_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
    (hQ.eventually hpath).filter_mono nhdsWithin_le_nhds] with y hy hy' hd
  rwa [hy' hy] at hd

/-- A positively separated subset of a compact part of the surface is finite. -/
theorem mass_packing {S K C : Set E3} {t : ℝ} (hs : embedded_surface S)
    (hk : IsCompact K) (hks : K ⊆ S) (hck : C ⊆ K) (ht : 0 < t)
    (hsep : C.Pairwise fun x y => ENNReal.ofReal t ≤ intrinsicEDist S x y) :
    C.Finite := by
  let U := fun x => {y | intrinsicEDist S x y < ENNReal.ofReal (t / 2)}
  have hU (x : E3) (hx : x ∈ K) : U x ∈ 𝓝[K] x :=
    nhdsWithin_mono x hks (mass_intrinsic_near hs (hks hx) (half_pos ht))
  obtain ⟨I, _, hI⟩ := hk.elim_nhdsWithin_subcover U hU
  have hf : (⋃ x ∈ (I : Set E3), C ∩ U x).Finite := by
    refine I.finite_toSet.biUnion fun x _ => Set.Subsingleton.finite ?_
    intro y hy z hz
    by_contra hne
    have h := (intrinsicEDist_triangle S y x z).trans_lt
      (ENNReal.add_lt_add ((intrinsicEDist_comm S y x).trans_lt hy.2) hz.2)
    rw [← ENNReal.ofReal_add (half_pos ht).le (half_pos ht).le, add_halves] at h
    exact h.not_ge (hsep hy.1 hz.1 hne)
  refine hf.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hI (hck hy))
  exact mem_iUnion₂.mpr ⟨x, hx, hy, hyx⟩

end RemovableSingularityLean.OneSidedCurvature
