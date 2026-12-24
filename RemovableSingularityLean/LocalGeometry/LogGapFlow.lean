/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Flow of a local height variation

§2 of `gaplemma`. Once an ambient field extends the height velocity
along short normal segments, ODE uniqueness identifies its actual flow with
the height variation. Compactness gives a single time interval for the patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {Y : W → W}

/-- Uniqueness on the shorter interval only needs Lipschitz control on the
compact union of the two trajectories. -/
private theorem flow_eq_on_interval {f g : ℝ → W} {a b : ℝ}
    (hY : ContDiff ℝ 1 Y) (hb : 0 < b) (hba : b < a)
    (hf : IsIntegralCurveOn f (fun _ => Y) (Ioo (-a) a)) (hg : Continuous g)
    (hd : ∀ t ∈ Ioo (-b) b, HasDerivAt g (Y (g t)) t) (h0 : f 0 = g 0) :
    EqOn f g (Ioo (-b) b) := by
  have hsub : Icc (-b) b ⊆ Ioo (-a) a := Icc_subset_Ioo (neg_lt_neg hba) hba
  let S := (f '' Icc (-b) b) ∪ (g '' Icc (-b) b)
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn
    (hf.continuousOn.mono hsub)).union (isCompact_Icc.image hg)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hY.locallyLipschitz.locallyLipschitzOn
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ => Y) (s := fun _ => S)
    (fun _ _ => hK) ⟨neg_lt_zero.mpr hb, hb⟩ ?_ ?_ h0
  · intro t ht
    have hta := hsub (Ioo_subset_Icc_self ht)
    exact ⟨(hf.isIntegralCurveAt (isOpen_Ioo.mem_nhds hta)).hasDerivAt,
      Or.inl (mem_image_of_mem f (Ioo_subset_Icc_self ht))⟩
  · exact fun t ht => ⟨hd t ht, Or.inr (mem_image_of_mem g (Ioo_subset_Icc_self ht))⟩

/-- On the compact part of a graph, every flow of the extended velocity
moves the height by `t * ψ x` for all sufficiently small times of either sign. -/
theorem gap_flow_eq_height {E : Type*} [TopologicalSpace E] {k : Set E}
    {X n : E → W} {h ψ : E → ℝ} {a δ : ℝ} {Φ : ℝ → W → W}
    (hk : IsCompact k) (hψ : ContinuousOn ψ k) (hY : ContDiff ℝ 1 Y)
    (hδ : 0 < δ)
    (hext : ∀ x ∈ k, ∀ r : ℝ, |r| < δ → Y (X x + (h x + r) • n x) = ψ x • n x)
    (ha : 0 < a) (h0 : Φ 0 = id)
    (hflow : ∀ y, IsIntegralCurveOn (fun t => Φ t y) (fun _ => Y) (Ioo (-a) a)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ k,
      Φ t (X x + h x • n x) = X x + (h x + t * ψ x) • n x := by
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hψ
  let B := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let b := min (a / 2) (δ / B)
  have hb : 0 < b := lt_min (half_pos ha) (div_pos hδ hB)
  have hba : b < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hb) hb] with t ht x hx
  let g := fun u : ℝ => X x + (h x + u * ψ x) • n x
  have hd (u : ℝ) (hu : u ∈ Ioo (-b) b) : HasDerivAt g (Y (g u)) u := by
    have hr : |u * ψ x| < δ := by
      have hp : |ψ x| ≤ B := (Real.norm_eq_abs _ ▸ hM x hx : |ψ x| ≤ M).trans (le_max_left _ _)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans_lt
        ((lt_div_iff₀ hB).mp ((abs_lt.mpr hu).trans_le (min_le_right _ _)))
    rw [show Y (g u) = ψ x • n x from hext x hx _ hr]
    simpa only [one_mul] using
      (((((hasDerivAt_id' u).mul_const (ψ x)).const_add (h x)).smul_const (n x)).const_add (X x))
  have heq : Φ 0 (X x + h x • n x) = g 0 := by
    simp only [h0, id_eq, g, zero_mul, add_zero]
  exact flow_eq_on_interval hY hb hba (hflow _) (by unfold g; fun_prop) hd heq ht

/-- The same interval works for all points where the ambient field vanishes. -/
theorem gap_flow_eq_of_zero {a : ℝ} {Φ : ℝ → W → W}
    (hY : ContDiff ℝ 1 Y) (ha : 0 < a) (h0 : Φ 0 = id)
    (hflow : ∀ y, IsIntegralCurveOn (fun t => Φ t y) (fun _ => Y) (Ioo (-a) a)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y, Y y = 0 → Φ t y = y := by
  have hb := half_pos ha
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hb) hb] with t ht y hy
  exact flow_eq_on_interval (g := fun _ => y) hY hb (half_lt_self ha) (hflow y)
    continuous_const (fun u _ => by rw [hy]; exact hasDerivAt_const _ _)
    (by rw [h0]; rfl) ht

end RemovableSingularityLean.LocalGeometry
