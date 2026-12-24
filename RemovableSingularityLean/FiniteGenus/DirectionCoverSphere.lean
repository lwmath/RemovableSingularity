/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionInverse
public import RemovableSingularityLean.FiniteGenus.DirectionCover
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import RemovableSingularityLean.FiniteGenus.Tangencies
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exceptional sets on the sphere of directions

§3. Rescale normal charts of the unit sphere so each
tangent vector has a lift of no larger norm throughout the chart.
The local parametrizations are Lipschitz on smaller neighborhoods.
They carry the exceptional sets in the parameter planes to sets of
zero two-dimensional Hausdorff measure on the sphere.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped NNReal RealInnerProductSpace Manifold

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Σ₁" => (Set.ofPred fun e : E3 => ‖e‖ = 1)

theorem embedded_unit_sphere : embedded_surface Σ₁ := by
  intro e he
  change ‖e‖ = 1 at he
  have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hc : ContDiffAt ℝ 2 (norm : E3 → ℝ) e := contDiffAt_norm ℝ hn
  refine ⟨fun y => ‖y‖ - 1, contMDiffAt_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using hc.sub (contDiffAt_const (c := (1 : ℝ)))
  · rw [mfderiv_eq_fderiv]
    have hd := hc.differentiableAt (by norm_num)
    erw [(hd.hasFDerivAt.sub_const 1).fderiv]
    exact norm_ne_zero_iff.mp ((norm_fderiv_norm hd).trans_ne one_ne_zero)
  · exact Eventually.of_forall fun _ => sub_eq_zero.symm

theorem dilated_chart {φ : Plane → E3} {n e : E3}
    (h : normal_chart Σ₁ e n φ) :
    let E := fun a : Plane => φ ((2 : ℝ) • a)
    ContDiffAt ℝ 1 E 0 ∧ ∀ᶠ a in 𝓝 (0 : Plane),
      ContDiffAt ℝ 1 E a ∧ (∀ᶠ b in 𝓝 a, ‖E b‖ = 1) ∧
        ∀ v, ‖v‖ ≤ ‖fderiv ℝ E a v‖ := by
  intro E
  let L := (2 : ℝ) • ContinuousLinearMap.id ℝ Plane
  have hL : L 0 = 0 := map_zero _
  have hc : ContDiffAt ℝ 1 φ (L 0) := by rw [hL]; exact h.2.2.1.of_le (by norm_num)
  have hE : ContDiffAt ℝ 1 E 0 := hc.comp 0 L.contDiff.contDiffAt
  have hu : ∀ᶠ a in 𝓝 (0 : Plane), ‖E a‖ = 1 := by
    have hl := L.continuous.tendsto 0
    rw [hL] at hl
    exact hl.eventually h.2.2.2.1
  obtain ⟨i, hi, _⟩ := h.2.2.2.2.2.1
  have hb (v : Plane) : ‖fderiv ℝ E 0 v‖ = 2 * ‖v‖ := by
    have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp 0 L.hasFDerivAt
    change ‖fderiv ℝ (φ ∘ L) 0 v‖ = _
    rw [hd.fderiv, hL, ContinuousLinearMap.comp_apply, hi, i.norm_map]
    change ‖(2 : ℝ) • v‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hs : ∀ᶠ a in 𝓝 (0 : Plane), ‖fderiv ℝ E 0 - fderiv ℝ E a‖ < 1 := by
    filter_upwards [(hE.continuousAt_fderiv one_ne_zero).eventually
      (ball_mem_nhds _ zero_lt_one)] with a ha
    rwa [dist_comm, dist_eq_norm] at ha
  refine ⟨hE, ?_⟩
  filter_upwards [hE.eventually (by norm_num), eventually_eventually_nhds.mpr hu, hs]
    with a ha ha' hs'
  refine ⟨ha, ha', fun v => ?_⟩
  have h1 := (fderiv ℝ E 0 - fderiv ℝ E a).le_opNorm v
  have h2 := norm_sub_norm_le (fderiv ℝ E 0 v) (fderiv ℝ E a v)
  rw [sub_apply] at h1
  rw [hb] at h2
  linarith only [h1, h2, mul_le_mul_of_nonneg_right hs'.le (norm_nonneg v)]


/-- A Lipschitz parametrization near any point of the sphere. The
differential expands lengths, preserving the constant in §3. -/
theorem sphere_direction_neighborhood (e : E3) (he : ‖e‖ = 1) :
    ∃ (E : Plane → E3) (D : Set Plane) (K : ℝ≥0),
      LipschitzOnWith K E D ∧ (∀ a ∈ D, ContDiffAt ℝ 1 E a ∧
        (∀ᶠ b in 𝓝 a, ‖E b‖ = 1) ∧ ∀ v, ‖v‖ ≤ ‖fderiv ℝ E a v‖) ∧
      ∀ᶠ y in 𝓝 e, ‖y‖ = 1 → y ∈ E '' D := by
  obtain ⟨n, φ, hφ⟩ := exists_normal_chart embedded_unit_sphere (x := e) he
  let E := fun a : Plane => φ ((2 : ℝ) • a)
  obtain ⟨hE, h⟩ := dilated_chart hφ
  obtain ⟨K, t, ht, hK⟩ := hE.exists_lipschitzOnWith
  obtain ⟨s, hs, hs'⟩ := eventually_iff_exists_mem.mp h
  refine ⟨E, t ∩ s, K, hK.mono inter_subset_left, fun a ha => hs' a ha.2, ?_⟩
  obtain ⟨Q, _, hQ⟩ := hφ.2.2.2.2.1
  let g := fun y => (2 : ℝ)⁻¹ • Q (y - e)
  have hg : Continuous g := (continuous_const (y := (2 : ℝ)⁻¹)).smul
    (Q.continuous.comp (continuous_id.sub (continuous_const (y := e))))
  have hg' : Tendsto g (𝓝 e) (𝓝 0) := by
    simpa only [g, sub_self, map_zero, smul_zero] using hg.tendsto e
  filter_upwards [hQ, hg'.eventually (inter_mem ht hs)] with y hy hm hy'
  refine ⟨g y, hm, ?_⟩
  unfold E g
  rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hy hy'

/-- Transfer a coordinate almost-everywhere statement to spherical
Hausdorff measure. Each chart may discard its own null set. -/
theorem ae_sphere_of_direction_charts {P : E3 → Prop}
    (h : ∀ (E : Plane → E3) (D : Set Plane), (∀ a ∈ D, ContDiffAt ℝ 1 E a ∧
        (∀ᶠ b in 𝓝 a, ‖E b‖ = 1) ∧ ∀ v, ‖v‖ ≤ ‖fderiv ℝ E a v‖) →
      ∀ᵐ a ∂(μH[2] : Measure Plane), a ∈ D → P (E a)) :
    ∀ᵐ e ∂(μH[2] : Measure E3), ‖e‖ = 1 → P e := by
  let B := {e : E3 | ‖e‖ = 1 → P e}ᶜ
  have hloc (e : E3) (he : e ∈ B) :
      ∃ U : Set E3, IsOpen U ∧ e ∈ U ∧ μH[2] (B ∩ U) = 0 := by
    have hu : ‖e‖ = 1 := by_contra fun hn => he (fun he' => (hn he').elim)
    obtain ⟨E, D, K, hK, hd, hc⟩ := sphere_direction_neighborhood e hu
    obtain ⟨U, hU, hcov⟩ := eventually_iff_exists_mem.mp hc
    let A := {a : Plane | ¬ (a ∈ D → P (E a))}
    have hs : A ⊆ D := fun _ ha => by_contra fun hn => ha (fun h => (hn h).elim)
    have hnull : μH[2] A = 0 := ae_iff.mp (h E D hd)
    have hnull' : μH[2] (E '' A) = 0 := by
      refine le_zero_iff.mp ((hK.mono hs).hausdorffMeasure_image_le (by norm_num) |>.trans ?_)
      rw [hnull, mul_zero]
    refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU,
      measure_mono_null ?_ hnull'⟩
    rintro y ⟨hy, hy'⟩
    have hy1 : ‖y‖ = 1 := by_contra fun hn => hy (fun h => (hn h).elim)
    obtain ⟨a, ha, rfl⟩ := hcov y (interior_subset hy') hy1
    exact ⟨a, fun h => hy (fun _ => h ha), rfl⟩
  rw [ae_iff]
  change μH[2] B = 0
  rcases B.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, measure_empty]
  let : Nonempty B := hne.to_subtype
  choose U ho hu hz using fun e : B => hloc e e.property
  obtain ⟨i, hi⟩ := (HereditarilyLindelofSpace.isLindelof B).indexed_countable_subcover
    U ho (fun e he => mem_iUnion.mpr ⟨⟨e, he⟩, hu ⟨e, he⟩⟩)
  apply measure_mono_null _ (measure_iUnion_null (fun k => hz (i k)))
  rw [← inter_iUnion]
  exact subset_inter (Subset.refl _) hi


variable {U : E3 × E3 → ℝ} {x : E3} {E : Plane → E3} {d : Plane}

/-- The normalized spatial gradient before passing to direction charts.
Only the values at unit directions enter the tangency maps. -/
@[expose] noncomputable def sphereDiskNormal (U : E3 × E3 → ℝ) (q : E3 × E3) : E3 :=
  normalize (gradient (fun y => U (y, q.2)) q.1)

private theorem height_parameter_in_chart
    (hu : DifferentiableAt ℝ U (x, E d)) (hE : ContDiffAt ℝ 1 E d)
    (h1 : ∀ᶠ b in 𝓝 d, ‖E b‖ = 1) (he : ∀ v, ‖v‖ ≤ ‖fderiv ℝ E d v‖)
    (hl : ∃ w, ⟪E d, w⟫ = 0 ∧ ‖w‖ ≤ 1 ∧
      ‖x‖ / 2 ≤ ‖fderiv ℝ (fun e => U (x, e)) (E d) w‖) :
    ‖x‖ / 2 ≤ ‖fderiv ℝ (fun b => U (x, E b)) d‖ := by
  obtain ⟨w, hw, hw', hlw⟩ := hl
  have hd := hE.differentiableAt one_ne_zero
  obtain ⟨v, hv, hle⟩ := centered_direction_lift (by simp [E3]) hd h1 he w hw
  have hf : DifferentiableAt ℝ (fun e => U (x, e)) (E d) :=
    (hu.hasFDerivAt.comp (E d) ((hasFDerivAt_const x _).prodMk (hasFDerivAt_id _))).differentiableAt
  have hg := hf.hasFDerivAt.comp d hd.hasFDerivAt
  apply hlw.trans
  rw [← hv]
  erw [hg.fderiv]
  exact ((fderiv ℝ _ _ |>.comp (fderiv ℝ E d)).le_opNorm v).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hle.trans hw'))

theorem diskNormal_in_chart
    (hN : ContDiffAt ℝ 1 (sphereDiskNormal U) (x, E d))
    (hg : gradient (fun y => U (y, E d)) x ≠ 0)
    (hb : directionError (sphereDiskNormal U ∘ Prod.mk x) (E d) < 1)
    (hE : ContDiffAt ℝ 1 E d) (h1 : ∀ᶠ b in 𝓝 d, ‖E b‖ = 1)
    (he : ∀ v, ‖v‖ ≤ ‖fderiv ℝ E d v‖) :
    let N := diskNormal (fun q : E3 × Plane => U (q.1, E q.2))
    ContDiffAt ℝ 1 N (x, d) ∧ (∀ᶠ q in 𝓝 (x, d), ‖N q‖ = 1) ∧
      Function.Injective (fun w => fderiv ℝ N (x, d) (0, w)) := by
  intro N
  have hc : ContDiffAt ℝ 1 N (x, d) :=
    hN.comp (x, d) (f := fun q : E3 × Plane => (q.1, E q.2))
      (contDiffAt_fst.prodMk (hE.comp (x, d) (f := Prod.snd) contDiffAt_snd))
  have hi : Function.Injective (fderiv ℝ E d) := by
    intro v w hvw
    have hh := he (v - w)
    rw [map_sub, hvw, sub_self, norm_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  refine ⟨hc, ?_, direction_chart_injective (Φ := id) (d := x)
    (hN.differentiableAt one_ne_zero) differentiableAt_id
    (hE.differentiableAt one_ne_zero) h1 hi hb⟩
  have hn : N (x, d) ≠ 0 := norm_ne_zero_iff.mp ((norm_normalize hg).trans_ne one_ne_zero)
  filter_upwards [hc.continuousAt.eventually_ne hn] with q hq
  exact norm_normalize (mt (normalize_eq_zero_iff _).mpr hq)


variable {S : Set E3} {R : ℝ}
local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)

/-- §3 for spherical Hausdorff measure. The family U and its unit
spatial gradient are represented by C¹ extensions around unit directions.
The zero-height bound is expressed by testing on a tangent vector of
norm at most one. For each good direction one parameter chart works
simultaneously for all its surface critical points. -/
theorem ae_spherical_surface_contacts (hs : embedded_surface S) (hp : (0 : E3) ∉ S)
    (hr : regular_radius S 0 R)
    (hu : ∀ e, ‖e‖ = 1 → ∀ x ∈ W, DifferentiableAt ℝ U (x, e))
    (hg : ∀ e, ‖e‖ = 1 → ∀ x ∈ W, gradient (fun y => U (y, e)) x ≠ 0)
    (hN : ∀ e, ‖e‖ = 1 → ∀ x ∈ W, ContDiffAt ℝ 1 (sphereDiskNormal U) (x, e))
    (hb : ∀ e, ‖e‖ = 1 → ∀ x ∈ W, directionError (sphereDiskNormal U ∘ Prod.mk x) e < 1)
    (hl : ∀ e, ‖e‖ = 1 → ∀ x ∈ W, U (x, e) = 0 →
      ∃ w, ⟪e, w⟫ = 0 ∧ ‖w‖ ≤ 1 ∧ ‖x‖ / 2 ≤ ‖fderiv ℝ (fun b => U (x, b)) e w‖) :
    ∀ᵐ e ∂(μH[2] : Measure E3), ‖e‖ = 1 →
      ∃ (E : Plane → E3) (d : Plane), E d = e ∧ ContDiffAt ℝ 1 E d ∧
        (∀ᶠ b in 𝓝 d, ‖E b‖ = 1) ∧ (∀ v, ‖v‖ ≤ ‖fderiv ℝ E d v‖) ∧
        ∀ x ∈ surface_critical S 0 R (fun y => U (y, e)), U (x, e) ≠ 0 ∧ dist x 0 < R ∧
          ∃ (ψ m : Plane → E3) (G : Plane → Plane),
            normal_chart S x (sphereDiskNormal U (x, e)) ψ ∧ m 0 = sphereDiskNormal U (x, e) ∧
            ContDiffAt ℝ 1 m 0 ∧ (∀ᶠ y in 𝓝 0, ‖m y‖ = 1) ∧
            (∀ᶠ y in 𝓝 0, ∀ v, ⟪m y, fderiv ℝ ψ y v⟫ = 0) ∧
            G 0 = d ∧ ContDiffAt ℝ 1 G 0 ∧ (fderiv ℝ G 0).det ≠ 0 ∧
            ∀ᶠ y in 𝓝 0, sphereDiskNormal U (ψ y, E (G y)) = m y := by
  apply ae_sphere_of_direction_charts
  intro E D hE
  let u := fun q : E3 × Plane => U (q.1, E q.2)
  have he (d) (hd : d ∈ D) := (hE d hd).2.1.self_of_nhds
  have hud (d) (hd : d ∈ D) (x) (hx : x ∈ W) : DifferentiableAt ℝ u (x, d) :=
    (hu _ (he d hd) x hx).comp (x, d) (f := fun q : E3 × Plane => (q.1, E q.2))
      (differentiableAt_fst.prodMk (((hE d hd).1.differentiableAt one_ne_zero).comp (x, d)
        (f := Prod.snd) differentiableAt_snd))
  have hNd (d) (hd : d ∈ D) (x) (hx : x ∈ W) := diskNormal_in_chart
    (hN _ (he d hd) x hx) (hg _ (he d hd) x hx) (hb _ (he d hd) x hx)
    (hE d hd).1 (hE d hd).2.1 (hE d hd).2.2
  have hl' (d) (hd : d ∈ D) (x) (hx : x ∈ W) (hz : u (x, d) = 0) :=
    height_parameter_in_chart (hu _ (he d hd) x hx)
      (hE d hd).1 (hE d hd).2.1 (hE d hd).2.2 (hl _ (he d hd) x hx hz)
  have h := ae_regular_surface_contacts (μH[Module.finrank ℝ Plane] : Measure Plane) hs hp hr hud
    (fun d hd x hx => (hNd d hd x hx).1) (fun d hd x hx => (hNd d hd x hx).2.1)
    (fun d hd x hx => (hNd d hd x hx).2.2) hl'
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at h
  filter_upwards [h] with d hd hd'
  exact ⟨E, d, rfl, (hE d hd').1, (hE d hd').2.1, (hE d hd').2.2, hd hd'⟩

end RemovableSingularityLean.FiniteGenus
