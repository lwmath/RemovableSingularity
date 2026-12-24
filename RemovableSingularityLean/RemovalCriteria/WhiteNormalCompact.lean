/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-!
# Compactness of the normal choices along a lifted segment

§2 and §3. At a limit point of a compact window the two normal
choices are the two signs of a single local defining gradient. This
retains an actual defining equation for a limiting unit normal.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set LocalGeometry NormedSpace

private theorem white_neg_equation {S : Set E3} {x : E3} {f : E3 → ℝ}
    (hf : defines_surface_at 2 f S x) :
    defines_surface_at 2 (-f) S x ∧ gapLocalNormal (-f) x = -gapLocalNormal f x := by
  have hc : ContDiffAt ℝ 2 f x := hf.1.contDiffAt
  refine ⟨⟨hc.neg.contMDiffAt, ?_, ?_⟩, ?_⟩
  · have hn := hf.2.1
    rw [mfderiv_eq_fderiv] at hn ⊢
    rw [fderiv_neg]
    exact neg_ne_zero.mpr hn
  · filter_upwards [hf.2.2] with y hy
    rw [Pi.neg_apply, neg_eq_zero]
    exact hy
  · simp only [gapLocalNormal, gradient, fderiv_neg, map_neg, normalize_neg]

private theorem white_normal_alternatives {S : Set E3} {x : E3} {f g : E3 → ℝ}
    (hx : x ∈ S) (hf : defines_surface_at 2 f S x) (hg : defines_surface_at 2 g S x) :
    gapLocalNormal g x = gapLocalNormal f x ∨ gapLocalNormal g x = -gapLocalNormal f x := by
  obtain ⟨_, hu, _, ht⟩ := (gap_local_normal_eventually hf).self_of_nhds
  obtain ⟨_, hv, _, ht'⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hf' : defines_surface_at 1 f S x := ⟨hf.1.of_le (by norm_num), hf.2⟩
  have hg' : defines_surface_at 1 g S x := ⟨hg.1.of_le (by norm_num), hg.2⟩
  apply hf'.normal_eq_or_eq_neg hg' hx (ν := gapLocalNormal f x) (η := gapLocalNormal g x)
  · exact norm_tangentSpace_vectorSpace.trans hu
  · exact norm_tangentSpace_vectorSpace.trans hv
  · rw [mfderiv_eq_fderiv]
    exact fun v => (ht v).mp
  · rw [mfderiv_eq_fderiv]
    exact fun v => (ht' v).mp

/-- Both unit normals are retained over every point of the compact window.
The surface need not admit a global continuous choice. -/
theorem white_compact_normals {S K : Set E3} (hs : embedded_surface S)
    (hc : IsCompact K) (hsub : K ⊆ S) :
    IsCompact {z : E3 × E3 | z.1 ∈ K ∧ ∃ f : E3 → ℝ,
      defines_surface_at 2 f S z.1 ∧ z.2 = gapLocalNormal f z.1} := by
  refine (hc.prod (isCompact_sphere (0 : E3) 1)).of_isClosed_subset ?_ ?_
  · apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro z hz
    by_cases h : z.1 ∈ K
    · obtain ⟨f, hf⟩ := hs z.1 (hsub h)
      have hp : z.2 ≠ gapLocalNormal f z.1 := fun he => hz ⟨h, f, hf, he⟩
      obtain ⟨hn, he⟩ := white_neg_equation hf
      have hm : z.2 ≠ -gapLocalNormal f z.1 := fun h' => hz ⟨h, -f, hn, h'.trans he.symm⟩
      have hu := gap_local_normal_eventually hf
      have hd : ContinuousAt (fun w : E3 × E3 => gapLocalNormal f w.1) z :=
        hu.self_of_nhds.1.continuousAt.comp (f := Prod.fst) continuousAt_fst
      have h₁ := (continuousAt_snd.sub hd).tendsto.eventually_ne (sub_ne_zero.mpr hp)
      have h₂ := (continuousAt_snd.sub hd.neg).tendsto.eventually_ne (sub_ne_zero.mpr hm)
      filter_upwards [(continuous_fst.tendsto z).eventually hu, h₁, h₂] with w hw hw₁ hw₂
      rintro ⟨hwK, g, hg, heg⟩
      rcases white_normal_alternatives (hsub hwK) hw.2.2.1 hg with h' | h'
      · exact sub_ne_zero.mp hw₁ (heg.trans h')
      · exact sub_ne_zero.mp hw₂ (heg.trans h')
    · filter_upwards [(continuous_fst.tendsto z).eventually (hc.isClosed.isOpen_compl.mem_nhds h)]
        with w hw
      exact fun he => hw he.1
  · rintro z ⟨hz, f, hf, he⟩
    refine ⟨hz, ?_⟩
    rw [mem_sphere, dist_zero_right, he]
    exact (gap_local_normal_eventually hf).self_of_nhds.2.1

end RemovableSingularityLean.RemovalCriteria
