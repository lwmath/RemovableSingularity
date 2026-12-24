/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarFamily
public import RemovableSingularityLean.LocalGeometry.GraphSegmentFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Polar coordinates along an arbitrary ray segment in the graph

§2. Given the central ray on a compact segment, produce nearby
rays with a common time slightly past its endpoint. The original ray is
only required to solve the geodesic equation within the closed interval.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


theorem exists_graph_polar_segment {u : E → ℝ} {U : Set E} {z : ℝ → E × E}
    {T θ : ℝ} {x a b : E} (hd : Module.finrank ℝ E = 2)
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (hT : 0 < T) (h0 : z 0 = rayInitial u x a b θ)
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, (z t).1 ∈ U) :
    ∃ (A B : Set ℝ) (L : ℝ) (F W : ℝ × ℝ → E) (j d : ℝ → ℝ → ℝ) (N : ℝ → ℝ → E),
      IsOpen A ∧ IsOpen B ∧ θ ∈ B ∧ T < L ∧ Icc 0 L ⊆ A ∧
      ContDiffOn ℝ 1 F (A ×ˢ B) ∧ ContDiffOn ℝ 1 W (A ×ˢ B) ∧ MapsTo F (A ×ˢ B) U ∧
      (∀ t ∈ Icc 0 T, (F (t, θ), W (t, θ)) = z t) ∧
      ∀ φ ∈ B, (F (0, φ), W (0, φ)) = rayInitial u x a b φ ∧
        IsIntegralCurveOn (fun s => (F (s, φ), W (s, φ))) (fun _ => graphSpray u) A ∧
        N φ 0 = graphBasis (fderiv ℝ u x) (rayTransverse a b φ) ∧
        IsGraphPolarRay u F W φ (Icc 0 L) (j φ) (d φ) (N φ) := by
  have he : uIcc 0 T = Icc 0 T := uIcc_of_le hT.le
  obtain ⟨A, D, _, _, n, Ψ, _, _, hA, hs, hD, hx, _, _, _, _, _, hi, heq, hc, hU, hreg, _⟩ :=
    exists_graph_segment_flow (T := T) (z := z) hd ho hu (he.symm ▸ hz)
      (fun t ht => hm t (he ▸ ht))
  rw [he] at hs heq
  obtain ⟨l, r, htr, hlr⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds (hs (right_mem_Icc.mpr hT.le)))
  obtain ⟨L, hL, hLr⟩ := exists_between htr.2
  have hsub : Icc 0 L ⊆ A := by
    intro s h
    rcases le_or_gt s T with hst | hst
    · exact hs ⟨h.1, hst⟩
    · exact hlr ⟨htr.1.trans hst, h.2.trans_lt hLr⟩
  let i := rayInitial u x a b
  let B := i ⁻¹' D
  have hB : IsOpen B := hD.preimage (contDiff_rayInitial u x a b).continuous
  have hθ : θ ∈ B := show rayInitial u x a b θ ∈ D from h0 ▸ hx
  let Φ := fun p : ℝ × ℝ => (Ψ (p.1 / n))^[n] (i p.2)
  have hΦ : ContDiffOn ℝ 1 Φ (A ×ˢ B) :=
    hreg.comp (contDiff_fst.prodMk
      ((contDiff_rayInitial u x a b).comp contDiff_snd)).contDiffOn
      (fun _ hp => ⟨hp.1, hp.2⟩)
  have hinit (φ : ℝ) (hφ : φ ∈ B) : Φ (0, φ) = rayInitial u x a b φ := hi _ hφ
  have hcurve (φ : ℝ) (hφ : φ ∈ B) :
      IsIntegralCurveOn (fun t => Φ (t, φ)) (fun _ => graphSpray u) A := hc _ hφ
  have hstay (t : ℝ) (ht : t ∈ A) (φ : ℝ) (hφ : φ ∈ B) : (Φ (t, φ)).1 ∈ U := hU _ ht _ hφ
  choose! j d N hn hr using fun φ (hφ : φ ∈ B) =>
    exists_polar_ray_of_family hd ho hu ha hb hab hA hB hΦ hinit hcurve hstay
      (hT.trans hL) hsub hφ
  refine ⟨A, B, L, _, _, j, d, N, hA, hB, hθ, hL, hsub, hΦ.fst, hΦ.snd,
    fun p hp => hstay _ hp.1 _ hp.2, ?_, fun φ hφ =>
      ⟨hinit φ hφ, hcurve φ hφ, hn φ hφ, hr φ hφ⟩⟩
  intro t ht
  change (Ψ (t / n))^[n] (rayInitial u x a b θ) = z t
  rw [← h0]
  exact heq t ht

end RemovableSingularityLean.LocalGeometry
