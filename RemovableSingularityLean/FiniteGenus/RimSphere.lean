/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionCoverSphere
public import RemovableSingularityLean.FiniteGenus.RimIncidence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.NormNum

/-!
# Integrated boundary count on the sphere

§3. Choose finitely many compact direction patches. The affine
inverse of each graph parametrization transports surface measure to a
measure dominated by a finite multiple of planar Hausdorff measure.
This transfers both integrability and the almost everywhere assertion
about simple zeros to the original direction sphere.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Σ₁" => (sphere (0 : E3) 1)

/-- Shrink the parametrization to a closed ball on which projection is
a left inverse. The image still contains a relative neighborhood of e. -/
theorem compact_direction_patch {e : E3} (he : e ∈ Σ₁) :
    ∃ (E : Plane → E3) (D : Set Plane) (K : ℝ≥0) (P : E3 → Plane),
      IsCompact D ∧ LipschitzOnWith K E D ∧ Continuous P ∧ LeftInvOn P E D ∧
      (∀ a ∈ D, ContDiffAt ℝ 1 E a ∧ (∀ᶠ b in 𝓝 a, ‖E b‖ = 1) ∧
        ∀ v, ‖v‖ ≤ ‖fderiv ℝ E a v‖) ∧
      ∀ᶠ y in 𝓝 e, y ∈ Σ₁ → y ∈ E '' D := by
  rw [mem_sphere, dist_zero_right] at he
  obtain ⟨n, φ, hφ⟩ := exists_normal_chart embedded_unit_sphere (x := e) he
  let E := fun a : Plane => φ ((2 : ℝ) • a)
  obtain ⟨hc, hd⟩ := dilated_chart hφ
  obtain ⟨K, t, ht, hK⟩ := hc.exists_lipschitzOnWith
  obtain ⟨Q, hleft, hright⟩ := hφ.2.2.2.2.1
  let P := fun y => (2 : ℝ)⁻¹ • Q (y - e)
  have hP : Continuous P := (continuous_const (y := (2 : ℝ)⁻¹)).smul
    (Q.continuous.comp (continuous_id.sub (continuous_const (y := e))))
  have hlim : Tendsto P (𝓝 e) (𝓝 0) := by
    simpa only [P, sub_self, map_zero, smul_zero] using hP.tendsto e
  have hl : ∀ᶠ a in 𝓝 (0 : Plane), P (E a) = a := by
    have h : Tendsto (fun a : Plane => (2 : ℝ) • a) (𝓝 0) (𝓝 0) := by
      have hc' : Continuous (fun a : Plane => (2 : ℝ) • a) :=
        (continuous_const (y := (2 : ℝ))).smul continuous_id
      simpa only [smul_zero] using hc'.tendsto 0
    filter_upwards [h.eventually hleft] with a ha
    unfold E P
    rw [ha, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ht (inter_mem hl hd))
  refine ⟨E, closedBall 0 r, K, P, isCompact_closedBall _ _, hK.mono (hsub.trans inter_subset_left),
    hP, fun a ha => (hsub ha).2.1, fun a ha => (hsub ha).2.2, ?_⟩
  filter_upwards [hright, hlim.eventually (closedBall_mem_nhds _ hr)] with y hy hmem hy'
  refine ⟨P y, hmem, ?_⟩
  unfold E P
  rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [mem_sphere, dist_zero_right] at hy'
  exact hy hy'

section Transfer

variable {E : Plane → E3} {P : E3 → Plane} {D : Set Plane} {K : ℝ≥0}

/-- The Lipschitz estimate is on E. Its left inverse P can be used to
pull back area even when the spherical function is only a.e. measurable. -/
theorem projected_area_le (hE : LipschitzOnWith K E D) (hP : Measurable P)
    (hi : LeftInvOn P E D) :
    Measure.map P ((μH[2] : Measure E3).restrict (E '' D)) ≤
      ((K : ℝ≥0∞) ^ (2 : ℕ)) • (μH[2] : Measure Plane).restrict D := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply hP hs, Measure.restrict_apply (hP hs), smul_apply,
    Measure.restrict_apply hs, smul_eq_mul]
  have hsub : P ⁻¹' s ∩ E '' D ⊆ E '' (s ∩ D) := by
    rintro y ⟨hy, a, ha, rfl⟩
    exact ⟨a, ⟨hi ha ▸ (show P (E a) ∈ s from hy), ha⟩, rfl⟩
  refine (measure_mono hsub).trans ?_
  simpa only [ENNReal.rpow_two] using
    (hE.mono (inter_subset_right (s := s))).hausdorffMeasure_image_le (d := 2) (by norm_num)

private theorem transfer_integrable {F : E3 → ℝ} (hD : IsCompact D)
    (hE : LipschitzOnWith K E D) (hP : Continuous P) (hi : LeftInvOn P E D)
    (hF : IntegrableOn (F ∘ E) D μH[2]) :
    IntegrableOn F (E '' D) μH[2] := by
  have hs : Integrable (F ∘ E) (Measure.map P ((μH[2] : Measure E3).restrict (E '' D))) :=
    (Integrable.smul_measure hF (by finiteness)).mono_measure
      (projected_area_le hE hP.measurable hi)
  have h : IntegrableOn ((F ∘ E) ∘ P) (E '' D) μH[2] := hs.comp_measurable hP.measurable
  refine h.congr_fun ?_ (hD.image_of_continuousOn hE.continuousOn).measurableSet
  rintro y ⟨a, ha, rfl⟩
  rw [Function.comp_apply, Function.comp_apply, hi ha]

private theorem transfer_ae {Good : E3 → Prop} (hD : IsCompact D)
    (hE : LipschitzOnWith K E D)
    (h : ∀ᵐ a ∂(μH[2] : Measure Plane), a ∈ D → Good (E a)) :
    ∀ᵐ e ∂(μH[2] : Measure E3).restrict (E '' D), Good e := by
  let A := {a : Plane | ¬ (a ∈ D → Good (E a))}
  have hA : A ⊆ D := fun _ ha => by_contra fun hn => ha (fun h => (hn h).elim)
  have hnull : μH[2] A = 0 := ae_iff.mp h
  have hnull' : μH[2] (E '' A) = 0 := by
    refine le_zero_iff.mp ((hE.mono hA).hausdorffMeasure_image_le (by norm_num) |>.trans ?_)
    rw [hnull, mul_zero]
  rw [ae_restrict_iff' (hD.image_of_continuousOn hE.continuousOn).measurableSet, ae_iff]
  apply measure_mono_null _ hnull'
  intro y hy
  obtain ⟨a, ha, rfl⟩ := (not_imp.mp hy).1
  exact ⟨a, fun h => (not_imp.mp hy).2 (h ha), rfl⟩

end Transfer

/-- A finite cover by compact spherical patches. The charts can overlap.
Every patch has both a Lipschitz bound and a continuous inverse on its image. -/
theorem finite_direction_patches :
    ∃ (I : Finset Σ₁) (E : I → Plane → E3) (D : I → Set Plane)
      (K : I → ℝ≥0) (P : I → E3 → Plane),
      (⋃ i, E i '' D i) = Σ₁ ∧
      ∀ i, IsCompact (D i) ∧ LipschitzOnWith (K i) (E i) (D i) ∧ Continuous (P i) ∧
        LeftInvOn (P i) (E i) (D i) ∧ ∀ a ∈ D i, ContDiffAt ℝ 1 (E i) a ∧
          (∀ᶠ b in 𝓝 a, ‖E i b‖ = 1) ∧ ∀ v, ‖v‖ ≤ ‖fderiv ℝ (E i) a v‖ := by
  choose E D K P hD hK hP hi hd hu using fun e : Σ₁ => compact_direction_patch e.property
  obtain ⟨I, hI⟩ := (isCompact_sphere (0 : E3) 1).elim_nhdsWithin_subcover'
    (fun e he => E ⟨e, he⟩ '' D ⟨e, he⟩)
    (fun e he => mem_nhdsWithin_iff_eventually.mpr (hu ⟨e, he⟩))
  refine ⟨I, fun i => E i, fun i => D i, fun i => K i, fun i => P i, ?_,
    fun i => ⟨hD i, hK i, hP i, hi i, hd i⟩⟩
  apply Subset.antisymm
  · intro y hy
    obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.mp hy
    rw [mem_sphere, dist_zero_right]
    exact (hd i a ha).2.1.self_of_nhds
  · intro y hy
    obtain ⟨e, he, hm⟩ := mem_iUnion₂.mp (hI hy)
    exact mem_iUnion.mpr ⟨⟨e, he⟩, hm⟩

/-- On a finite atlas, almost everywhere conclusions and integrability
of a real function pass from the closed parameter pieces to the sphere. -/
theorem integrable_on_direction_sphere {F : E3 → ℝ} {Good : E3 → Prop}
    (h : ∀ (E : Plane → E3) (D : Set Plane), IsCompact D →
      (∀ a ∈ D, ContDiffAt ℝ 1 E a ∧ (∀ᶠ b in 𝓝 a, ‖E b‖ = 1) ∧
        ∀ v, ‖v‖ ≤ ‖fderiv ℝ E a v‖) →
      (∀ᵐ a ∂(μH[2] : Measure Plane), a ∈ D → Good (E a)) ∧ IntegrableOn (F ∘ E) D μH[2]) :
    (∀ᵐ e ∂(μH[2] : Measure E3).restrict Σ₁, Good e) ∧ IntegrableOn F Σ₁ μH[2] := by
  obtain ⟨I, E, D, K, P, hcov, hall⟩ := finite_direction_patches
  have hh (i : I) := h (E i) (D i) (hall i).1 (hall i).2.2.2.2
  rw [← hcov, ae_restrict_iUnion_iff, integrableOn_finite_iUnion]
  constructor
  · intro i
    exact transfer_ae (hall i).1 (hall i).2.1 (hh i).1
  · intro i
    exact transfer_integrable (hall i).1 (hall i).2.1 (hall i).2.2.1 (hall i).2.2.2.1 (hh i).2

variable {U : E3 × E3 → ℝ} {S : Set E3} {R ρ : ℝ}

local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "B" => (fun e : E3 => rim_critical S 0 R (fun y => U (y, e)))

/-- A simple zero of the conormal component in a regular boundary arc.
Only the values at the given unit direction e occur in the equation. -/
@[expose] def simple_spherical_rim_zero (S : Set E3) (R : ℝ) (U : E3 × E3 → ℝ)
    (e x : E3) : Prop :=
  ∃ (γ : ℝ → E3) (t : ℝ), γ t = x ∧ ContDiffAt ℝ 2 γ t ∧ deriv γ t ≠ 0 ∧
    (∀ᶠ s in 𝓝 t, γ s ∈ S ∧ dist (γ s) 0 = R) ∧
    ⟪sphereDiskNormal U (γ t, e), deriv γ t⟫ = 0 ∧
    deriv (fun s => ⟪sphereDiskNormal U (γ s, e), deriv γ s⟫) t ≠ 0

/-- §3. On the unit sphere almost every direction has a finite
set of simple boundary critical points and the number of these points
is integrable for two-dimensional Hausdorff measure. -/
theorem rim_count_on_sphere (hs : embedded_surface S)
    (hp : proper_in S (ball 0 ρ \ {0})) (hρ : R < ρ) (hR : 0 < R)
    (hr : regular_radius S 0 R)
    (hu : ∀ e, ‖e‖ = 1 → ∀ x ∈ W, DifferentiableAt ℝ U (x, e))
    (hg : ∀ e, ‖e‖ = 1 → ∀ x ∈ W, gradient (fun y => U (y, e)) x ≠ 0)
    (hN : ∀ e, ‖e‖ = 1 → ∀ x ∈ W, ContDiffAt ℝ 1 (sphereDiskNormal U) (x, e))
    (hb : ∀ e, ‖e‖ = 1 → ∀ x ∈ W, directionError (sphereDiskNormal U ∘ Prod.mk x) e < 1) :
    let b := fun e : E3 => (B e).ncard
    (∀ᵐ e ∂(μH[2] : Measure E3).restrict Σ₁,
      (B e).Finite ∧ ∀ z ∈ B e, simple_spherical_rim_zero S R U e z.val) ∧
      AEMeasurable b ((μH[2] : Measure E3).restrict Σ₁) ∧
      (∫⁻ e in Σ₁, (b e : ℝ≥0∞) ∂μH[2]) < ∞ ∧ IntegrableOn (fun e => (b e : ℝ)) Σ₁ μH[2] := by
  intro b
  let Good := fun e : E3 => (B e).Finite ∧ ∀ z ∈ B e, simple_spherical_rim_zero S R U e z.val
  have hh : (∀ᵐ e ∂(μH[2] : Measure E3).restrict Σ₁, Good e) ∧
      IntegrableOn (fun e => (b e : ℝ)) Σ₁ μH[2] := by
    apply integrable_on_direction_sphere
    intro E D hD hE
    let u := fun q : E3 × Plane => U (q.1, E q.2)
    have he (d) (hd : d ∈ D) := (hE d hd).2.1.self_of_nhds
    have hud (d) (hd : d ∈ D) (x) (hx : x ∈ W) : DifferentiableAt ℝ u (x, d) :=
      (hu _ (he d hd) x hx).comp (x, d) (f := fun q : E3 × Plane => (q.1, E q.2))
        (differentiableAt_fst.prodMk (((hE d hd).1.differentiableAt one_ne_zero).comp (x, d)
          (f := Prod.snd) differentiableAt_snd))
    have hNd (d) (hd : d ∈ D) (x) (hx : x ∈ W) := diskNormal_in_chart
      (hN _ (he d hd) x hx) (hg _ (he d hd) x hx) (hb _ (he d hd) x hx)
      (hE d hd).1 (hE d hd).2.1 (hE d hd).2.2
    have hh := rim_count_on_direction_patch (μH[Module.finrank ℝ Plane] : Measure Plane)
      hs hp hρ hR hr hD hud (fun d hd x hx => (hNd d hd x hx).1)
      (fun d hd x hx => (hNd d hd x hx).2.1) (fun d hd x hx => (hNd d hd x hx).2.2)
      (w := 1) measurable_one (M := 1) (by simp)
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hh
    obtain ⟨ha, _, _, hi⟩ := hh
    rw [withDensity_one] at hi
    refine ⟨ha, hi.integrableOn.congr_fun ?_ hD.measurableSet⟩
    intro d hd
    have heq : {z ∈ B (E d) | d ∈ D} = B (E d) :=
      Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, hd⟩⟩
    change ({z ∈ B (E d) | d ∈ D}.ncard : ℝ) = ((B (E d)).ncard : ℝ)
    rw [heq]
  obtain ⟨ha, hi⟩ := hh
  have h : Integrable (fun e => (b e : ℝ)) ((μH[2] : Measure E3).restrict Σ₁) := hi
  refine ⟨ha, ?_, ?_, hi⟩
  · simpa only [Function.comp_def, Nat.floor_natCast] using
      (Nat.measurable_floor (R := ℝ)).comp_aemeasurable h.aemeasurable
  · simpa only [HasFiniteIntegral, Real.eNorm_natCast] using h.hasFiniteIntegral

end RemovableSingularityLean.FiniteGenus
