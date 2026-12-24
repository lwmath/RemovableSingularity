/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarSegment
public import RemovableSingularityLean.LocalGeometry.PolarPatch
import Mathlib.Tactic.Linarith

/-!
# Regular endpoints of unit-speed graph rays

§2. Work directly from a prescribed geodesic and an upper curvature
bound on that segment. The radius is chosen first, independently of the
graph, the segment and its direction.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


/-- Any initial unit velocity in the graph metric is the angle-zero member
of an orthonormal circle of initial data. -/
theorem exists_rayInitial {u : E → ℝ} {x v : E} (hd : Module.finrank ℝ E = 2)
    (hv : graphMetric (fderiv ℝ u x) v v = 1) :
    ∃ a b : E, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫ = 0 ∧ (x, v) = rayInitial u x a b 0 := by
  let p := fderiv ℝ u x
  let a := graphFrameInv p (graphBasis p) v
  have he : graphBasis p a = v := graphFrameInv_right (graphMetric_graphBasis p) v
  have ha := graphMetric_graphBasis p a a
  rw [he, real_inner_self_eq_norm_sq, show graphMetric p v v = 1 from hv] at ha
  have hi : ¬ Function.Injective (innerSL ℝ a) := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective
      (f := (innerSL ℝ a).toLinearMap) h
    rw [hd, Module.finrank_self] at hle
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hle
  obtain ⟨y, z, hyz, hne⟩ := Function.not_injective_iff.mp hi
  refine ⟨a, ‖y - z‖⁻¹ • (y - z), ?_, ?_, ?_, ?_⟩
  · nlinarith [norm_nonneg a]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
  · rw [real_inner_smul_right, inner_sub_right, show ⟪a, y⟫ = ⟪a, z⟫ from hyz, sub_self, mul_zero]
  · simp only [rayInitial, rayDirection, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, add_zero, show graphBasis (fderiv ℝ u x) a = v from he]

/-- Every sufficiently short unit-speed segment has a regular polar chart
at its endpoint. The inverse uses that ray, and its radial coordinate has
gradient equal to the given terminal velocity. This is a local branch,
without a minimizing or global injectivity assertion. -/
theorem exists_polar_endpoint_radius (C : ℝ) :
    ∃ r > 0, ∀ {U : Set E} {u : E → ℝ} {T : ℝ} {z : ℝ → E × E},
      Module.finrank ℝ E = 2 → IsOpen U → ContDiffOn ℝ 2 u U → 0 < T → T ≤ r →
      IsIntegralCurveOn z (fun _ => graphSpray u) (Icc 0 T) →
      (∀ s ∈ Icc 0 T, (z s).1 ∈ U) →
      graphMetric (fderiv ℝ u (z 0).1) (z 0).2 (z 0).2 = 1 →
      (∀ s ∈ Icc 0 T, graphRayCurvature u z s ≤ C) →
      ∃ (a b : E) (F W : ℝ × ℝ → E) (V : Set E) (G : E → ℝ × ℝ),
        ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫ = 0 ∧
        (∀ s ∈ Icc 0 T, (F (s, 0), W (s, 0)) = z s) ∧
        ContDiffAt ℝ 1 F (T, 0) ∧ ContDiffAt ℝ 1 W (T, 0) ∧
        Function.Injective (fderiv ℝ F (T, 0)) ∧
        IsOpen V ∧ (z T).1 ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ 1 G V ∧
        G (z T).1 = (T, 0) ∧ (∀ᶠ q in 𝓝 (T, 0), G (F q) = q) ∧
        ContDiffOn ℝ 2 (fun y => (G y).1) V ∧
        (∀ v, fderiv ℝ (fun y => (G y).1) (z T).1 v =
          graphMetric (fderiv ℝ u (z T).1) (z T).2 v) ∧
        ∀ x ∈ V, F (G x) = x ∧ 0 < (G x).1 ∧
          (F (0, (G x).2), W (0, (G x).2)) = rayInitial u (z 0).1 a b (G x).2 ∧
          IsIntegralCurveOn (fun s => (F (s, (G x).2), W (s, (G x).2)))
            (fun _ => graphSpray u) (Icc 0 (G x).1) ∧
          (∀ s ∈ Icc 0 (G x).1, F (s, (G x).2) ∈ U) ∧
          ∀ v, fderiv ℝ (fun y => (G y).1) x v =
            graphMetric (fderiv ℝ u x) (W (G x)) v := by
  obtain ⟨r, hr, hcmp⟩ := exists_regular_polar_radius (E := E) C
  refine ⟨r, hr, ?_⟩
  intro U u T z hd ho hu hT htr hz hm hv hk
  obtain ⟨a, b, ha, hb, hab, h0⟩ := exists_rayInitial hd hv
  obtain ⟨A, B, L, F, W, j, d, N, _, hB, hθ, hL, hs, hf, hw, hU, heq, h⟩ :=
    exists_graph_polar_segment (z := z) hd ho hu ha hb hab hT h0 hz hm
  let D := Ioo 0 L ×ˢ B
  have hop : IsOpen D := isOpen_Ioo.prod hB
  have hsub : D ⊆ A ×ˢ B := prod_mono (Ioo_subset_Icc_self.trans hs) (Subset.refl _)
  have hp : (T, (0 : ℝ)) ∈ D := ⟨⟨hT, hL⟩, hθ⟩
  have hK (s : ℝ) (h' : s ∈ Icc 0 T) :
      graphRayCurvature u (fun t => (F (t, 0), W (t, 0))) s ≤ C := by
    have hx : F (s, 0) = (z s).1 := congrArg Prod.fst (heq s h')
    simpa only [graphRayCurvature, hx] using hk s h'
  obtain ⟨_, hi, _⟩ := hcmp (h 0 hθ).2.2.2 hT htr (Icc_subset_Icc_right hL.le)
    (((hf.mono hsub).contDiffAt (hop.mem_nhds hp)).differentiableAt one_ne_zero) hK
  obtain ⟨V, G, hV, hmem, hvu, hg, hG, he, hgp, hleft, hrad, hgrad⟩ :=
    exists_graph_polar_inverse hd ho hu hop (hf.mono hsub) (hw.mono hsub)
      (hU.mono_left hsub) (fun q hq =>
        ⟨_, _, _, _, Ioo_subset_Icc_self hq.1, (h q.2 hq.2).2.2.2⟩) hp hi
  have heT := heq T (right_mem_Icc.mpr hT.le)
  have hx : F (T, 0) = (z T).1 := congrArg Prod.fst heT
  rw [hx] at hmem hgp
  refine ⟨a, b, F, W, V, G, ha, hb, hab, heq,
    (hf.mono hsub).contDiffAt (hop.mem_nhds hp), (hw.mono hsub).contDiffAt (hop.mem_nhds hp),
    hi, hV, hmem, hvu, hG,
    hgp, hleft, hrad, ?_, ?_⟩
  · intro v
    rw [hgrad _ hmem, hgp, show W (T, 0) = (z T).2 from congrArg Prod.snd heT]
  intro x hx'
  obtain ⟨ht, hφ⟩ := hg hx'
  exact ⟨he x hx', ht.1, (h _ hφ).1,
    (h _ hφ).2.1.mono ((Icc_subset_Icc_right ht.2.le).trans hs),
    fun _ h' => hU ⟨hs (Icc_subset_Icc_right ht.2.le h'), hφ⟩, hgrad _ hx'⟩

end RemovableSingularityLean.LocalGeometry
