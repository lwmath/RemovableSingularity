/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local extension of a height variation

§2 in a Euclidean chart. The inverse function theorem supplies a base
projection in a tube around one point of the graph. Use a cutoff equal to
one in a smaller tube to keep the extension constant along normal fibers.
The test function is only required to be C¹ on the base chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter
open scoped Topology

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- At a regular point of the normal coordinates, fix the patch and tube
width before the test. The ambient support is compact in any prescribed
open neighborhood of the point. -/
theorem exists_gap_local_field {s : Set E} {V : Set W} {X n : E → W} {h : E → ℝ}
    {x₀ : E} {A : (E × ℝ) ≃L[ℝ] W}
    (hs : IsOpen s) (hx : x₀ ∈ s) (hV : IsOpen V) (hy : X x₀ + h x₀ • n x₀ ∈ V)
    (hX : ContDiffAt ℝ 1 X x₀) (hn : ContDiffAt ℝ 1 n x₀) (hh : ContinuousAt h x₀)
    (hA : HasFDerivAt (fun p : E × ℝ => X p.1 + p.2 • n p.1)
      (A : (E × ℝ) →L[ℝ] W) (x₀, h x₀)) :
    ∃ (U : Set E) (δ : ℝ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ s ∧ 0 < δ ∧
      ∀ ψ : E → ℝ, ContDiffOn ℝ 1 ψ s →
        ∃ Y : W → W, ContDiff ℝ 1 Y ∧ HasCompactSupport Y ∧ tsupport Y ⊆ V ∧
          ∀ x ∈ U, ∀ r : ℝ, |r| < δ → Y (X x + (h x + r) • n x) = ψ x • n x := by
  let F := fun p : E × ℝ => X p.1 + p.2 • n p.1
  let p₀ := (x₀, h x₀)
  let y₀ := F p₀
  have hF : ContDiffAt ℝ 1 F p₀ :=
    (hX.comp p₀ contDiffAt_fst).add (contDiffAt_snd.smul (hn.comp p₀ contDiffAt_fst))
  let J := hF.localInverse hA one_ne_zero
  have hJ : ContDiffAt ℝ 1 J y₀ := hF.to_localInverse hA one_ne_zero
  have hleft : ∀ᶠ p in 𝓝 p₀, J (F p) = p :=
    (hF.hasStrictFDerivAt hA one_ne_zero).eventually_left_inverse
  have hJ₀ : J y₀ = p₀ := hleft.self_of_nhds
  let P := fun y => (J y).1
  have hP : ContDiffAt ℝ 1 P y₀ := hJ.fst
  have hP₀ : P y₀ = x₀ := congrArg Prod.fst hJ₀
  have hg : ∀ᶠ y in 𝓝 y₀, y ∈ V ∧ P y ∈ s ∧
      ContDiffAt ℝ 1 P y ∧ ContDiffAt ℝ 1 n (P y) := by
    have hp := hP.continuousAt
    rw [ContinuousAt, hP₀] at hp
    exact (hV.eventually_mem hy).and ((hp.eventually (hs.eventually_mem hx)).and
      ((hP.eventually (by simp)).and (hp.eventually (hn.eventually (by simp)))))
  obtain ⟨O, hO, ho, hyO⟩ := _root_.mem_nhds_iff.mp hg
  obtain ⟨K, hK, h₀K, hKO⟩ := exists_compact_between isCompact_singleton ho
    (singleton_subset_iff.mpr hyO)
  obtain ⟨B, hB, hKB, hBO⟩ := exists_compact_between hK ho hKO
  obtain ⟨χ, hχ, -, hχB, hχK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_interior hK.isClosed hKB
  let shift (p : E × ℝ) := (p.1, h p.1 + p.2)
  have hc : ContinuousAt shift (x₀, 0) :=
    continuousAt_fst.prodMk ((hh.comp continuousAt_fst).add continuousAt_snd)
  have ht : Tendsto shift (𝓝 (x₀, 0)) (𝓝 p₀) := by
    simpa only [ContinuousAt, shift, p₀, add_zero] using hc
  have hmem : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)),
      J (F (shift p)) = shift p ∧ F (shift p) ∈ interior K :=
    ht.eventually (hleft.and (hF.continuousAt.eventually
      (isOpen_interior.eventually_mem (h₀K (mem_singleton y₀)))))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hmem
  obtain ⟨δ, hδ, hvδ⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨interior u ∩ s, δ, isOpen_interior.inter hs, ⟨mem_interior_iff_mem_nhds.mpr hu, hx⟩,
    inter_subset_right, hδ, ?_⟩
  intro ψ hψ
  let Y := fun y => χ y • (ψ (P y) • n (P y))
  have hsupp : tsupport Y ⊆ B := by
    apply closure_minimal _ hB.isClosed
    intro y hy'
    apply interior_subset
    rw [← hχB]
    intro he
    exact hy' (show χ y • (ψ (P y) • n (P y)) = 0 by rw [he, zero_smul])
  refine ⟨Y, ?_, hB.of_isClosed_subset (isClosed_tsupport Y) hsupp,
    hsupp.trans (hBO.trans fun _ h' => (hO h').1), ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases h : y ∈ B
    · obtain ⟨-, hys, hp, hn'⟩ := hO (hBO h)
      exact hχ.contDiffAt.smul (((hψ.contDiffAt (hs.mem_nhds hys)).comp y hp).smul
        (hn'.comp y hp))
    · have he : Y =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hB.isClosed.isOpen_compl.mem_nhds h] with z hz
        by_contra hne
        exact hz (hsupp (subset_closure hne))
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x hx' r hr
    have hrv : r ∈ v := hvδ (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hr)
    obtain ⟨he, hK'⟩ := huv (show (x, r) ∈ u ×ˢ v from ⟨interior_subset hx'.1, hrv⟩)
    have hpx : P (F (shift (x, r))) = x := congrArg Prod.fst he
    change χ (F (shift (x, r))) • (ψ (P (F (shift (x, r)))) • n (P (F (shift (x, r))))) = _
    rw [hpx, (hχK _).mp (interior_subset hK'), one_smul]

end RemovableSingularityLean.LocalGeometry
