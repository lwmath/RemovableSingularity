/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartScale
import RemovableSingularityLean.LocalGeometry.ChartScaleBounds

/-!
# A common third-derivative modulus for rescaled integrands

§2. Take the supremum of all oscillations at distance at most
a given radius, allowing every center and scale. Include zero so the
same construction works on the empty compact subchart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology

private theorem rs_common_modulus {A X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    (S : A → Set X) (D : A → X → Y) (B : ℝ) (hb : ∀ a, ∀ x ∈ S a, ‖D a x‖ ≤ B)
    (hu : ∀ ε > 0, ∃ δ > 0, ∀ a, ∀ x ∈ S a, ∀ y ∈ S a, dist x y < δ →
      dist (D a x) (D a y) < ε) :
    ∃ ω : ℝ → ℝ, Monotone ω ∧ ω 0 = 0 ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ a, ∀ x ∈ S a, ∀ y ∈ S a, dist (D a x) (D a y) ≤ ω (dist x y) := by
  let R (r : ℝ) := insert 0 {d : ℝ | ∃ a, ∃ x ∈ S a, ∃ y ∈ S a,
    dist x y ≤ r ∧ d = dist (D a x) (D a y)}
  have hz (r) : (0 : ℝ) ∈ R r := mem_insert _ _
  have hbd (r) : BddAbove (R r) := by
    refine ⟨max 0 (B + B), ?_⟩
    rintro d (rfl | ⟨a,x,hx,y,hy,_,rfl⟩)
    · exact le_max_left _ _
    · exact (dist_le_norm_add_norm _ _).trans
        ((add_le_add (hb a x hx) (hb a y hy)).trans (le_max_right _ _))
  have hpos (r) := le_csSup (hbd r) (hz r)
  refine ⟨fun r => sSup (R r), ?_, le_antisymm ?_ (hpos 0), ?_, ?_⟩
  · intro r s hrs
    refine csSup_le_csSup (hbd s) ⟨0,hz r⟩ ?_
    rintro d (rfl | ⟨a,x,hx,y,hy,hxy,rfl⟩)
    · exact hz s
    · exact Or.inr ⟨a,x,hx,y,hy,hxy.trans hrs,rfl⟩
  · refine csSup_le ⟨0,hz 0⟩ ?_
    rintro d (rfl | ⟨a,x,_,y,_,hxy,rfl⟩)
    · exact le_rfl
    · rw [dist_le_zero.mp hxy, dist_self]
  · refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun r => hb.trans_le (hpos r), ?_⟩
    intro ε hε
    obtain ⟨η,hη,hηε⟩ := exists_between hε
    obtain ⟨δ,hδ,h⟩ := hu η hη
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ)] with r hr
    refine lt_of_le_of_lt (csSup_le ⟨0,hz r⟩ ?_) hηε
    rintro d (rfl | ⟨a,x,hx,y,hy,hxy,rfl⟩)
    · exact hη.le
    · exact (h a x hx y hy (hxy.trans_lt hr)).le
  · intro a x hx y hy
    exact le_csSup (hbd _) (Or.inr ⟨a,x,hx,y,hy,le_rfl,rfl⟩)

local notation "P" => E3 × E3

/-- One modulus controls the third derivative in joint operator norm,
including at the frozen scale. Only the two original positions need
to belong to the compact set. -/
theorem rs_third_modulus {F : P → ℝ} {U : Set E3}
    (hF : ∀ x ∈ U, ∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 F (x, z))
    {C : Set E3} (hC : IsCompact C) (hsub : C ⊆ U) :
    ∃ ω : ℝ → ℝ, Monotone ω ∧ ω 0 = 0 ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ x₀ : E3, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p q : P,
        x₀ + t • p.1 ∈ C → x₀ + t • q.1 ∈ C → ‖p.2‖ = 1 → ‖q.2‖ = 1 →
        dist (iteratedFDeriv ℝ 3 (chartScale F x₀ t) p)
          (iteratedFDeriv ℝ 3 (chartScale F x₀ t) q) ≤ ω (dist p q) := by
  let K := C ×ˢ Metric.sphere (0 : E3) 1
  have hc : IsCompact K := hC.prod (isCompact_sphere _ _)
  have hreg (p : P) (hp : p ∈ K) : ContDiffAt ℝ 3 F p :=
    hF _ (hsub hp.1) _ (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp hp.2).trans_ne one_ne_zero))
  have hcont : ContinuousOn (iteratedFDeriv ℝ 3 F) K :=
    fun p hp => ((hreg p hp).continuousAt_iteratedFDeriv (by decide)).continuousWithinAt
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hcont
  let A := E3 × Icc (0 : ℝ) 1
  let S (a : A) := {p : P | a.1 + a.2.val • p.1 ∈ C ∧ ‖p.2‖ = 1}
  let D (a : A) := iteratedFDeriv ℝ 3 (chartScale F a.1 a.2.val)
  have hb (a : A) (p : P) (hp : p ∈ S a) : ‖D a p‖ ≤ B := by
    have hk : (a.1 + a.2.val • p.1,p.2) ∈ K := ⟨hp.1,mem_sphere_zero_iff_norm.mpr hp.2⟩
    exact (norm_iteratedFDeriv_chartScale_le (p := p) a.2.property (hreg _ hk) le_rfl).trans
      (hB _ hk)
  have hu (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ a, ∀ p ∈ S a, ∀ q ∈ S a, dist p q < δ → dist (D a p) (D a q) < ε := by
    obtain ⟨δ,hδ,h⟩ := chartScale_third_uniform hF hC hsub ε hε
    exact ⟨δ,hδ,fun a p hp q hq => h _ _ a.2.property p q hp.1 hq.1 hp.2 hq.2⟩
  obtain ⟨ω,hm,hz,ht,hω⟩ := rs_common_modulus S D B hb hu
  exact ⟨ω,hm,hz,ht,fun x₀ t ht p q hp hq hpn hqn =>
    hω (x₀,⟨t,ht⟩) p ⟨hp,hpn⟩ q ⟨hq,hqn⟩⟩

end RemovableSingularityLean.LocalGeometry
