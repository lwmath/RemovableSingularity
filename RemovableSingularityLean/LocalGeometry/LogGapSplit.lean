/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapDensity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Energy outside a compact patch

§1 and §2. Replacing a compact patch by another compact patch
inside the energy window preserves the contribution of the rest of the
surface, provided the new patch misses that remainder. The replacement can
meet the old patch, and neither patch needs a negligible boundary.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter MeasureTheory
open scoped Topology

local notation "W" => EuclideanSpace ℝ (Fin 3)

/-- The energy of the unchanged region is independent of the replacement
and of the density witnesses supplied by the localized energies. -/
theorem gap_energy_split {G : W × W → ℝ} {S V k : Set W} {a : ℝ}
    (hG : ∀ (y v : W) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (ha : has_energy (fun y v => G (y, v)) S V a)
    (hk : IsCompact k) (hks : k ⊆ S ∩ V) :
    ∃ C : ℝ, ∀ b : Set W, IsCompact b → b ⊆ V → Disjoint (S \ k) b →
      ∀ e : ℝ, has_energy (fun y v => G (y, v)) ((S \ k) ∪ b) V e →
        ∃ d : W → ℝ, IntegrableOn d b (surfaceMeasure W) ∧
          (∀ y ∈ b, surface_density (fun z v => G (z, v)) ((S \ k) ∪ b) y (d y)) ∧
          e = C + ∫ y in b, d y ∂surfaceMeasure W := by
  obtain ⟨hm, d₀, hi, hd, ha₀⟩ := ha
  refine ⟨a - ∫ y in k, d₀ y ∂surfaceMeasure W, ?_⟩
  rintro b hb hbV hdis e ⟨_, d, hi', hd', he⟩
  have heq : ((S \ k) ∪ b) ∩ V = ((S ∩ V) \ k) ∪ b := by
    rw [union_inter_distrib_right, inter_eq_left.mpr hbV]
    exact congrArg (· ∪ b) (inter_right_comm S kᶜ V)
  rw [heq] at hi' he
  have hib := hi'.mono_set subset_union_right
  have hdis' : Disjoint ((S ∩ V) \ k) b :=
    disjoint_left.mpr fun _ hz => disjoint_left.mp hdis ⟨hz.1.1, hz.2⟩
  refine ⟨d, hib, fun y hy => hd' y ⟨Or.inr hy, hbV hy⟩, ?_⟩
  rw [he, setIntegral_union hdis' hb.measurableSet (hi'.mono_set subset_union_left) hib,
    ha₀, ← setIntegral_sdiff hk.measurableSet hi hks]
  refine congrArg (· + _) (setIntegral_congr_fun (hm.diff hk.measurableSet) ?_)
  intro y hy
  have hyk : y ∈ S \ k := ⟨hy.1.1, hy.2⟩
  have hyb : y ∉ b := disjoint_left.mp hdis hyk
  refine gap_surface_density_congr hG ?_ (hd' y ⟨Or.inl hyk, hy.1.2⟩) (hd y hy.1)
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hy.2,
    hb.isClosed.isOpen_compl.mem_nhds hyb] with z hzk hzb
  exact ⟨fun hz => (Or.resolve_right hz hzb).1, fun hz => Or.inl ⟨hz, hzk⟩⟩

end RemovableSingularityLean.LocalGeometry
