/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Integral bounds from a family of local estimates

For the interior estimates in §2, transfer estimates
on small balls to a compact superlevel set via disjoint balls.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)


variable {A B : Set Plane} {g h : Plane → ℝ} {s : ℝ}

/-- Integrating a nonnegative function over a finite union. -/
theorem graph_integral_union_le (hg : ∀ x, 0 ≤ g x) {U : Plane → Set Plane} (t : Finset Plane)
    (hu : ∀ x ∈ t, MeasurableSet (U x)) (hi : ∀ x ∈ t, IntegrableOn g (U x)) :
    (∫ y in ⋃ x ∈ t, U x, g y) ≤ ∑ x ∈ t, ∫ y in U x, g y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hx]
    simp only [Finset.forall_mem_insert] at hu hi
    have ht := integrableOn_finset_iUnion.mpr hi.2
    rw [← sdiff_union_self, setIntegral_union disjoint_sdiff_left
      (t.measurableSet_biUnion hu.2) (hi.1.mono_set sdiff_subset) ht]
    exact add_le_add (setIntegral_mono_set hi.1 (ae_of_all _ hg) (ae_of_all _ sdiff_subset))
      (ih hu.2 hi.2)

/-- A disjoint family controls the total on a compact set if the
fourfold enlargements satisfy a reverse integral comparison. -/
theorem graph_integral_vitali_le (ha : IsCompact A) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hig : IntegrableOn g B) (hih : IntegrableOn h B)
    (hloc : ∀ x ∈ A, ∃ t : ℝ, 0 < t ∧ t ≤ s ∧ ball x (4 * t) ⊆ B ∧
      (∫ y in ball x (4 * t), g y) ≤ ∫ y in ball x t, h y) :
    (∫ y in A, g y) ≤ ∫ y in B, h y := by
  classical
  choose! r hr using hloc
  obtain ⟨u, hu, hd, hc⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball A id r s
      (fun x hx => (hr x hx).2.1) 4 (by norm_num)
  let U := fun x => ball x (4 * r x)
  let V := fun x => ball x (r x)
  have hcov : A ⊆ ⋃ x ∈ u, U x := by
    intro x hx
    obtain ⟨z, hz, h⟩ := hc x hx
    exact mem_iUnion₂.mpr ⟨z, hz, h (mem_ball_self (hr x hx).1)⟩
  obtain ⟨v, hv, hf, he⟩ := ha.elim_finite_subcover_image (fun _ _ => isOpen_ball) hcov
  let t := hf.toFinset
  have he' : A ⊆ ⋃ x ∈ t, U x := by simpa [t] using he
  have htu : (t : Set Plane) ⊆ u := by simpa [t] using hv
  have hta : (t : Set Plane) ⊆ A := htu.trans hu
  have hUb : ∀ x ∈ t, U x ⊆ B := fun x hx => (hr x (hta hx)).2.2.1
  have hVb : ∀ x ∈ t, V x ⊆ B := by
    intro x hx
    have := (hr x (hta hx)).1
    exact (ball_subset_ball (by linarith : r x ≤ 4 * r x)).trans (hUb x hx)
  have hig' : ∀ x ∈ t, IntegrableOn g (U x) := fun x hx => hig.mono_set (hUb x hx)
  calc
    _ ≤ ∫ y in ⋃ x ∈ t, U x, g y :=
      setIntegral_mono_set (integrableOn_finset_iUnion.mpr hig') (ae_of_all _ hg)
        (ae_of_all _ he')
    _ ≤ ∑ x ∈ t, ∫ y in U x, g y :=
      graph_integral_union_le hg t (fun _ _ => measurableSet_ball) hig'
    _ ≤ ∑ x ∈ t, ∫ y in V x, h y :=
      Finset.sum_le_sum fun x hx => (hr x (hta hx)).2.2.2
    _ = ∫ y in ⋃ x ∈ t, V x, h y :=
      (integral_biUnion_finset t (fun _ _ => measurableSet_ball) (Set.Pairwise.mono htu hd)
        (fun x hx => hih.mono_set (hVb x hx))).symm
    _ ≤ _ := setIntegral_mono_set hih (ae_of_all _ hh) (ae_of_all _ (iUnion₂_subset hVb))

end RemovableSingularityLean.LocalGeometry
