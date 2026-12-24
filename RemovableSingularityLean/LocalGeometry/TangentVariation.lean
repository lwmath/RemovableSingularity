/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentCosine
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Accumulating the normal estimate along an intrinsic competitor

§2. Compare to the variation function of each continuous path.
Continuous induction avoids differentiability or constant speed of
the competitor and in particular allows pauses.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature Metric
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S K : Set Space} {x y n : Space} {f : Space → ℝ} {C R L : ℝ}

private theorem intrinsicEDist_le_initial_variation {p : Path x y} (hp : range p ⊆ S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    intrinsicEDist S x (p.extend t) ≤ eVariationOn p.extend (Icc 0 1) := by
  let f := fun s : ℝ => t * s
  have hm : MapsTo f (Icc 0 1) (Icc 0 1) :=
    fun _ hs => ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_right ht.1 hs.2).trans ht.2⟩
  have hc : ContinuousOn (p.extend ∘ f) (Icc 0 1) :=
    (p.continuous_extend.comp (continuous_const.mul continuous_id)).continuousOn
  let q := Path.ofLine hc
    (show (p.extend ∘ f) 0 = x by simp [f])
    (show (p.extend ∘ f) 1 = p.extend t by simp [f])
  have hq : range q ⊆ S := by
    rintro _ ⟨s, rfl⟩
    change p.extend (f s) ∈ S
    rw [p.extend_apply (hm s.property)]
    exact hp (mem_range_self _)
  refine iInf₂_le_of_le q hq ?_
  have he : EqOn q.extend (p.extend ∘ f) (Icc 0 1) := fun _ hs => q.extend_apply hs
  rw [eVariationOn.congr he]
  exact eVariationOn.comp_le_of_monotoneOn _ _ (fun _ _ _ _ h =>
    mul_le_mul_of_nonneg_left h ht.1) hm

/-- Every intermediate point costs at most the length of the original path. -/
theorem intrinsicEDist_le_path_variation {p : Path x y} (hp : range p ⊆ S) :
    ∀ z ∈ range p, intrinsicEDist S x z ≤ eVariationOn p.extend (Icc 0 1) := by
  rintro _ ⟨t, rfl⟩
  have h := intrinsicEDist_le_initial_variation hp t.property
  rwa [p.extend_apply t.property] at h

private theorem oscillation_le_variation {g : Space → ℝ} {γ : ℝ → Space}
    (hC : 0 ≤ C) (hg : ContinuousOn g S) (hc : Continuous γ) (hm : MapsTo γ (Icc 0 1) S)
    (hb : BoundedVariationOn γ (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝[S] (γ t), g (γ t) - g z ≤ C * dist (γ t) z) :
    g (γ 0) - g (γ 1) ≤ C * (eVariationOn γ (Icc 0 1)).toReal := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  let V := variationOnFromTo γ (Icc 0 1) 0
  have hv : ContinuousOn V (Icc 0 1) := fun t ht =>
    (hb.continuousWithinAt_variationOnFromTo_iff h₀ ht).mpr (hc.continuousWithinAt)
  let A := {t | g (γ 0) - g (γ t) - C * V t ≤ 0}
  have ha : IsClosed (A ∩ Icc 0 1) := by
    rw [inter_comm]
    exact ((continuousOn_const.sub (hg.comp hc.continuousOn hm)).sub
      (continuousOn_const.mul hv)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hstart : 0 ∈ A := by simp [A, V, variationOnFromTo.self]
  suffices (1 : ℝ) ∈ A by
    change g (γ 0) - g (γ 1) - C * V 1 ≤ 0 at this
    simpa only [V, variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self, sub_nonpos] using this
  apply ha.mem_of_ge_of_forall_exists_gt hstart zero_le_one
  rintro t ⟨ht, ht₀, ht₁⟩
  have hti : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀, ht₁.le⟩
  have hlim : Tendsto γ (𝓝[>] t) (𝓝[S] (γ t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.continuousWithinAt,
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT ht₁)).mono fun _ hs => hm ⟨ht₀.trans hs.1.le, hs.2⟩⟩
  obtain ⟨s, hs, hd⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ht₁)).and
    (hlim.eventually (h t hti))).exists
  have hsi : s ∈ Icc (0 : ℝ) 1 := ⟨ht₀.trans hs.1.le, hs.2⟩
  have hdist : dist (γ t) (γ s) ≤ variationOnFromTo γ (Icc 0 1) t s := by
    rw [variationOnFromTo.eq_of_le _ _ hs.1.le]
    exact (hb.mono inter_subset_left).dist_le ⟨hti, le_rfl, hs.1.le⟩ ⟨hsi, hs.1.le, le_rfl⟩
  refine ⟨s, ?_, hs⟩
  change g (γ 0) - g (γ t) - C * V t ≤ 0 at ht
  change g (γ 0) - g (γ s) - C * V s ≤ 0
  have hadd : V t + variationOnFromTo γ (Icc 0 1) t s = V s :=
    variationOnFromTo.add hb.locallyBoundedVariationOn h₀ hti hsi
  rw [← hadd, mul_add]
  linarith [mul_le_mul_of_nonneg_left hdist hC]

/-- Every point of the open intrinsic ball satisfies the same inclination
estimate. No chosen shortest path enters this bound. -/
theorem tangentCosine_intrinsic (hS : embedded_surface S) (hx : x ∈ S)
    (hC : 0 ≤ C) (hcurv : ∀ z ∈ S, intrinsicEDist S x z < ENNReal.ofReal R →
      gapBaseCurvature S z ≤ C)
    (hy : intrinsicEDist S x y < ENNReal.ofReal R) :
    1 - tangentCosine S (gapBaseNormal S x x) y ≤ (C + 1) * R := by
  unfold intrinsicEDist at hy
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp hy
  obtain ⟨hm, hl⟩ := iInf_lt_iff.mp hp
  have hmap : MapsTo p.extend (Icc 0 1) S := by
    intro t ht
    rw [p.extend_apply ht]
    exact hm (mem_range_self _)
  have hn := norm_gapBaseNormal hS hx
  have hpos := add_nonneg hC zero_le_one
  have h := oscillation_le_variation hpos (continuousOn_tangentCosine hS (gapBaseNormal S x x))
    p.continuous_extend hmap hl.ne_top (fun t ht =>
      eventually_tangentCosine_le hS (hmap ht) hn (hcurv _ (hmap ht)
        ((intrinsicEDist_le_initial_variation hm ht).trans_lt hl)))
  rw [p.extend_zero, p.extend_one, show tangentCosine S (gapBaseNormal S x x) x = 1 by
    simp [tangentCosine, hn]] at h
  exact h.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_lt_of_lt_ofReal hl).le hpos)

end RemovableSingularityLean.LocalGeometry
