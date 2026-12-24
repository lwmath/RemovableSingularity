/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RimSphere
public import RemovableSingularityLean.FiniteGenus.TotalCurvature
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.NormNum

/-!
# Spherical target charts in the area estimate

§3. An undilated atlas has differential bounded by two after
shrinking the patches. The projection in each chart is Lipschitz, so
spherical almost everywhere estimates and the integrable rim count
pull back to planar Hausdorff measure.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace Function

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Σ₁" => (sphere (0 : E3) 1)

variable {P : E3 → Plane} {θ : Plane → E3} {D : Set Plane}

/-- Compact direction coordinates used to project the angular inverse.
The inverse chart need only be regular on the compact parameter set. -/
@[expose] def angular_patch (P : E3 → Plane) (θ : Plane → E3) (D : Set Plane) : Prop :=
  IsCompact D ∧ ContDiff ℝ 1 P ∧ (∃ K, LipschitzWith K P) ∧ LeftInvOn P θ D ∧
  MapsTo θ D Σ₁ ∧ ∀ a ∈ D, ContDiffAt ℝ 1 θ a ∧ ‖fderiv ℝ θ a‖ ≤ 2

private theorem angular_patch_at {e : E3} (he : e ∈ Σ₁) :
    ∃ (P : E3 → Plane) (θ : Plane → E3) (D : Set Plane), angular_patch P θ D ∧
      ∀ᶠ z in 𝓝 e, z ∈ Σ₁ → P z ∈ D ∧ θ (P z) = z := by
  rw [mem_sphere, dist_zero_right] at he
  obtain ⟨n, θ, hθ⟩ := exists_normal_chart embedded_unit_sphere (x := e) he
  obtain ⟨Q, hleft, hright⟩ := hθ.2.2.2.2.1
  let P := fun y => Q (y - e)
  have hc : ContDiff ℝ 1 P := Q.contDiff.comp (contDiff_id.sub contDiff_const)
  have hlim : Tendsto P (𝓝 e) (𝓝 0) := by
    simpa only [P, sub_self, map_zero] using hc.continuous.tendsto e
  have hd : ContDiffAt ℝ 1 θ 0 := hθ.2.2.1.of_le (by norm_num)
  obtain ⟨i, hi, _⟩ := hθ.2.2.2.2.2.1
  have hbound : ‖fderiv ℝ θ 0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [hi, i.norm_map, one_mul]
  have hnb := (hd.continuousAt_fderiv one_ne_zero).norm.eventually
    (gt_mem_nhds (lt_of_le_of_lt hbound (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hleft (inter_mem hθ.2.2.2.1 (inter_mem (hd.eventually (by norm_num)) hnb)))
  refine ⟨P, θ, closedBall 0 r, ⟨isCompact_closedBall _ _, hc, ?_, fun _ ha => (hsub ha).1,
    fun _ ha => mem_sphere.mpr ((dist_zero_right _).trans (hsub ha).2.1),
    fun _ ha => ⟨(hsub ha).2.2.1, ?_⟩⟩, ?_⟩
  · refine ⟨‖Q‖₊, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa only [P, dist_sub_right] using Q.lipschitzWith.dist_le_mul (x - e) (y - e)
  · exact le_of_lt (hsub ha).2.2.2
  · filter_upwards [hright, hlim.eventually (closedBall_mem_nhds _ hr)] with z hz hmem hs
    rw [mem_sphere, dist_zero_right] at hs
    exact ⟨hmem, hz hs⟩

/-- A finite undilated atlas. Each direction has a patch with the
projection identities valid on a whole relative neighborhood. -/
theorem finite_angular_patches :
    ∃ (I : Finset Σ₁) (P : I → E3 → Plane) (θ : I → Plane → E3) (D : I → Set Plane),
      (∀ i, angular_patch (P i) (θ i) (D i)) ∧ ∀ e ∈ Σ₁, ∃ i,
        ∀ᶠ z in 𝓝 e, z ∈ Σ₁ → P i z ∈ D i ∧ θ i (P i z) = z := by
  choose P θ D hp heq using fun e : Σ₁ => angular_patch_at e.property
  let V := fun i : Σ₁ => {e : E3 | ∀ᶠ z in 𝓝 e, z ∈ Σ₁ → P i z ∈ D i ∧ θ i (P i z) = z}
  obtain ⟨I, hI⟩ := (isCompact_sphere (0 : E3) 1).elim_nhdsWithin_subcover'
    (fun e he => V ⟨e, he⟩) (fun e he => mem_nhdsWithin_of_mem_nhds
      (eventually_eventually_nhds.mpr (heq ⟨e, he⟩)))
  refine ⟨I, fun i => P i, fun i => θ i, fun i => D i, fun i => hp i, fun e he' => ?_⟩
  obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (hI he')
  exact ⟨⟨i, hi⟩, hm⟩

private theorem angular_patch.aemeasurable (h : angular_patch P θ D) :
    AEMeasurable θ ((μH[2] : Measure Plane).restrict D) := by
  have hc : ContinuousOn θ D := fun a ha =>
    (h.2.2.2.2.2 a ha).1.continuousAt.continuousWithinAt
  exact hc.aemeasurable h.1.measurableSet

/-- Spherical area dominates the pushforward of planar area, up to a
finite factor for the chosen projection. -/
theorem angular_patch.area_le (h : angular_patch P θ D) :
    ∃ K : ℝ≥0, Measure.map θ ((μH[2] : Measure Plane).restrict D) ≤
      ((K : ℝ≥0∞) ^ (2 : ℕ)) • (μH[2] : Measure E3).restrict Σ₁ := by
  obtain ⟨K, hK⟩ := h.2.2.1
  refine ⟨K, Measure.le_iff.mpr fun s hs => ?_⟩
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable hs, Measure.restrict_apply' h.1.measurableSet,
    smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  have hsub : θ ⁻¹' s ∩ D ⊆ P '' (s ∩ Σ₁) := by
    rintro a ⟨ha, ha'⟩
    exact ⟨θ a, ⟨ha, h.2.2.2.2.1 ha'⟩, h.2.2.2.1 ha'⟩
  refine (measure_mono hsub).trans ?_
  simpa only [ENNReal.rpow_two] using
    (hK.lipschitzOnWith (s := s ∩ Σ₁)).hausdorffMeasure_image_le (d := 2) (by norm_num)

/-- Pull back a spherical a.e. conclusion using the Lipschitz projection. -/
theorem angular_patch.ae {p : E3 → Prop} (h : angular_patch P θ D)
    (hp : ∀ᵐ e ∂(μH[2] : Measure E3).restrict Σ₁, p e) :
    ∀ᵐ a ∂(μH[2] : Measure Plane), a ∈ D → p (θ a) := by
  obtain ⟨K, hK⟩ := h.area_le
  rw [← ae_restrict_iff' h.1.measurableSet]
  exact ae_of_ae_map h.aemeasurable (ae_mono hK (Measure.ae_smul_measure hp _))

/-- The pullback of a spherical integrable function is integrable on
the compact parameter set. -/
theorem angular_patch.integrableOn {f : E3 → ℝ} (h : angular_patch P θ D)
    (hf : IntegrableOn f Σ₁ μH[2]) :
    IntegrableOn (f ∘ θ) D μH[2] := by
  obtain ⟨K, hK⟩ := h.area_le
  have hi : Integrable f (Measure.map θ ((μH[2] : Measure Plane).restrict D)) :=
    (Integrable.smul_measure hf (by finiteness)).mono_measure hK
  exact hi.comp_aemeasurable h.aemeasurable


section Multiplicity

variable {ι J : Type*} [Fintype ι]
    {P : ι → E3 → Plane} {θ : ι → Plane → E3} {D : ι → Set Plane}
    {u : J → Set Plane} {p : J → Plane → E3} {F : J → Plane → Plane}
    {Z : E3 → Set E3}

/-- Bound a planar multiplicity by summing the counts over all spherical
patches above the planar coordinate. The sets of physical points can be
arbitrary. Only the spherical a.e. majorant has to be integrable. -/
private theorem finite_angular_multiplicity
    (hatlas : ∀ i, angular_patch (P i) (θ i) (D i))
    (hmatch : ∀ j, ∀ x ∈ u j, ∃ i, F j x ∈ D i ∧ p j x ∈ Z (θ i (F j x)))
    {A : E3 → ℝ} (hA : IntegrableOn A Σ₁ μH[2])
    (hZ : ∀ᵐ e ∂(μH[2] : Measure E3).restrict Σ₁, Measure.count (Z e) ≤ ENNReal.ofReal (A e)) :
    (∫⁻ y, Measure.count (⋃ j, p j '' (u j ∩ F j ⁻¹' {y})) ∂(μH[2] : Measure Plane)) < ∞ := by
  let B := fun i => (D i).indicator (fun a => ‖A (θ i a)‖)
  have hi : Integrable (fun a => ∑ i, B i a) (μH[2] : Measure Plane) := by
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    exact ((hatlas i).integrableOn hA.norm).integrable_indicator (hatlas i).1.measurableSet
  have hh := ae_all_iff.mpr (fun i => (hatlas i).ae hZ)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral)
  filter_upwards [hh] with a ha
  have hb (i) (_ : i ∈ Finset.univ) : 0 ≤ B i a :=
    indicator_nonneg (fun _ _ => norm_nonneg _) _
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg hb), ENNReal.ofReal_sum_of_nonneg hb]
  let T := fun i => {x | a ∈ D i ∧ x ∈ Z (θ i a)}
  have hsub : (⋃ j, p j '' (u j ∩ F j ⁻¹' {a})) ⊆ ⋃ i, T i := by
    intro x hx
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨i, hi⟩ := hmatch j z hz.1
    have he : F j z = a := hz.2
    rw [he] at hi
    exact mem_iUnion.mpr ⟨i, hi⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hd : a ∈ D i
  · have hs : T i ⊆ Z (θ i a) := fun _ hx => hx.2
    refine (measure_mono hs).trans ((ha i hd).trans ?_)
    rw [show B i a = _ from indicator_of_mem hd _]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · have ht : T i = ∅ := eq_empty_of_forall_notMem fun _ hx => hd hx.1
    rw [ht, measure_empty]
    exact zero_le

variable [Countable J]

/-- The area formula with different target charts for different source
pieces. Both the rim integral and the saddle count are on the physical
sphere with its two-dimensional Hausdorff measure. -/
theorem finite_angular_area (hatlas : ∀ i, angular_patch (P i) (θ i) (D i))
    (hu : ∀ j, MeasurableSet (u j)) (hi : ∀ j, InjOn (p j) (u j))
    (hd : Pairwise (Disjoint on fun j => p j '' u j))
    (hF : ∀ j, ∀ x ∈ u j, DifferentiableAt ℝ (F j) x)
    (hmatch : ∀ j, ∀ x ∈ u j, ∃ i, F j x ∈ D i ∧ p j x ∈ Z (θ i (F j x)))
    (g₀ : ℕ) {b : E3 → ℕ} (hb : IntegrableOn (fun e => (b e : ℝ)) Σ₁ μH[2])
    (hZ : ∀ᵐ e ∂(μH[2] : Measure E3).restrict Σ₁,
      (Z e).Finite ∧ (Z e).ncard ≤ 6 * g₀ + 6 * b e) :
    (∑' j, ∫⁻ x in u j, ENNReal.ofReal |(fderiv ℝ (F j) x).det| ∂μH[2]) < ∞ := by
  let A := fun e => (6 * g₀ + 6 * b e : ℝ)
  have hc : IntegrableOn (fun _ => (6 * g₀ : ℝ)) Σ₁ μH[2] := by
    refine (integrable_on_direction_sphere (F := fun _ => (6 * g₀ : ℝ))
      (Good := fun _ => True) ?_).2
    intro E D hD _
    have hfin : (μH[Module.finrank ℝ Plane] : Measure Plane) D < ∞ := hD.measure_lt_top
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hfin
    exact ⟨Eventually.of_forall fun _ _ => trivial, integrableOn_const hfin.ne⟩
  have ha : IntegrableOn A Σ₁ μH[2] := hc.add (hb.const_mul 6)
  have he := (area_formula_charts (μH[Module.finrank ℝ Plane] : Measure Plane) hu hi hd hF
    (w := fun _ => 1) measurable_const).2
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at he
  simp only [mul_one] at he
  rw [he]
  refine finite_angular_multiplicity hatlas hmatch ha ?_
  filter_upwards [hZ] with e he'
  rw [Measure.count_apply_finite _ he'.1, ← ncard_eq_toFinset_card _ he'.1]
  have hcast : A e = ((6 * g₀ + 6 * b e : ℕ) : ℝ) := by simp [A]
  rw [hcast, ENNReal.ofReal_natCast]
  exact_mod_cast he'.2

end Multiplicity

end RemovableSingularityLean.FiniteGenus
