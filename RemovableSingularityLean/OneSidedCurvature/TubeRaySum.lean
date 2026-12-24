/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRayFlow
import RemovableSingularityLean.OneSidedCurvature.MassPartition
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Ring

/-!
# Summing low-height area over nearest-center cells

§4. Partition the union of intrinsic balls before
summing. The curvature and tilt contributions are counted once
even when the balls have large overlap.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3


theorem tube_ray_sum
    {S U K C : Set E3} {a t R η L : ℝ}
    {H f D : E3 → ℝ}
    (ht : 0 < t) (hR : 2 ≤ R) (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : η * Real.log R ≤ 1)
    (ha : 2 * a = R * t) (hL : 0 ≤ L) (hshort : L * (R * t) ^ 2 ≤ 1 / 8)
    (hS : embedded_surface S) (hf : ContinuousOn f S)
    (hreg : ∀ y ∈ S, ContDiffAt ℝ 1 H y)
    (hb : ∀ y ∈ S, f y ∈ Icc (0 : ℝ) 1 ∧ ‖gapBaseGradient S H y‖ ≤ 2 * f y)
    (hD : Measurable (S.domRestrict D))
    (hp : proper_in S U) (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hC : C.Finite) (hz : C ⊆ S)
    (hsub : ∀ b ∈ C, ∀ y ∈ S, intrinsicEDist S b y < E (R * t) → y ∈ K)
    (hcurv : ∀ y ∈ S ∩ K, massGauss S y ≤ L ∧ -massGauss S y ≤ 2 * D y ^ 2 + L) :
    let V := {y ∈ S | ∃ b ∈ C, intrinsicEDist S b y < E (R * t)}
    (∫⁻ y in V, if H y < 2 * t then (1 : ℝ≥0∞) else 0 ∂μ) ≤
      E ((R * t) ^ 2) * (Nat.card C * (E svAreaFactor * E (8 * Real.pi)) +
        E ((4 + 1024 * Real.exp 1) * (1 + Real.log R)) *
          ∫⁻ y in S ∩ K, tubeRayEnergy H f D t η y ∂μ) := by
  intro V
  obtain ⟨rank,hr⟩ := Set.countable_iff_exists_injOn.mp hC.countable
  let M := massCell S C rank a
  let W := fun y => if H y < 2 * t then (1 : ℝ≥0∞) else 0
  let G := tubeRayEnergy H f D t η
  let B := E ((4 + 1024 * Real.exp 1) * (1 + Real.log R))
  let A := E svAreaFactor * E (8 * Real.pi)
  have hc : V ⊆ ⋃ b ∈ C, M b := by
    rintro y ⟨hy,b,hb',hyb⟩
    rw [← ha] at hyb
    obtain ⟨w,hw,hy'⟩ := massCell_cover hC hy hb' (by rwa [intrinsicEDist_comm]) rank
    exact mem_iUnion₂.mpr ⟨w,hw,hy'⟩
  have hm (b) (hb' : b ∈ C) : M b ⊆ S ∩ K := by
    intro y hy
    refine ⟨hy.1,hsub b hb' y hy.1 ?_⟩
    rw [← ha]
    exact hy.2.1
  have hm' (b) (_ : b ∈ C) : MeasurableSet (M b) :=
    measurableSet_massCell hS (measurableSet_gap_surface hS) hC rank a b
  have hdis : C.PairwiseDisjoint M := massCell_disjoint hr
  have hbound (b : C) : (∫⁻ y in M b, W y ∂μ) ≤
      E ((R * t) ^ 2) * (A + B * ∫⁻ y in M b, G y ∂μ) :=
    tube_ray_flow ht hR hη hsmall ha hL hshort hS hf hreg hb hD hp ho hk hku hC
      b.property hm (hm' b b.property) (hz b.property) hcurv
  have hsum : (∑' _ : C, A) = Nat.card C * A := by
    let := hC.fintype
    rw [tsum_fintype,Nat.card_eq_fintype_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hcover : (⋃ b ∈ C, M b) ⊆ S ∩ K := iUnion₂_subset hm
  refine (lintegral_mono_set (f := W) hc).trans ?_
  rw [lintegral_biUnion hC.countable hm' hdis]
  refine (tsum_le_tsum hbound).trans ?_
  rw [ENNReal.tsum_mul_left,tsum_add,hsum,ENNReal.tsum_mul_left,
    ← lintegral_biUnion hC.countable hm' hdis]
  exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (lintegral_mono_set hcover) _)) _


end RemovableSingularityLean.OneSidedCurvature
