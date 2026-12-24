/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherStationaryTest
import RemovableSingularityLean.OneSidedCurvature.HigherChartAgree
import RemovableSingularityLean.OneSidedCurvature.HigherGlobalFields
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum

/-!
# Common representatives for the two higher integrability tests

§4. The logarithmic gradient and rotated angular flux
agree on overlaps. At exponent zero this gives equality of the two
divergences. Select representatives before any exponent or cutoff.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set LocalGeometry Filter Topology RemovalCriteria
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1
local notation "H" => ball (0 : E3) (1 / 2)

variable {F : E3 → E3 → ℝ} {S : Set E3}

private theorem higher_match_three (A B : HigherFluxChart F S)
    (hh : ∀ x ∈ U, ∀ z : E3, F x (-z) = F x z)
    {V f g : E3 → ℝ}
    (hf : IntegrableOn f (S ∩ A.O) μ) (hg : IntegrableOn g (S ∩ B.O) μ)
    (h : higherLocalTest S A.O V f A.L A.Y 0) (h' : higherLocalTest S B.O V g B.L B.Y 0) :
    ∀ᵐ z ∂(μ).restrict ((S ∩ A.O) ∩ (S ∩ B.O)),
      A.L z = B.L z ∧ A.Y z = B.Y z ∧ f z = g z := by
  have he := A.agree B hh
  have heq : (S ∩ A.O) ∩ (S ∩ B.O) = S ∩ (A.O ∩ B.O) :=
    Subset.antisymm (fun _ hz => ⟨hz.1.1,hz.1.2,hz.2.2⟩)
      (fun _ hz => ⟨⟨hz.1,hz.2.1⟩,hz.1,hz.2.2⟩)
  rw [heq] at he ⊢
  have ho : IsOpen (A.O ∩ B.O) := isOpen_interior.inter isOpen_interior
  have hd := higher_div_unique ho (hf.mono_set (inter_subset_inter (Subset.refl _) inter_subset_left))
    (hg.mono_set (inter_subset_inter (Subset.refl _) inter_subset_right))
    (h.mono inter_subset_left) (h'.mono inter_subset_right) (he.mono fun _ hz => hz.2)
  filter_upwards [he, hd] with z hz hz' using ⟨hz.1,hz.2,hz'⟩

theorem higher_stationary_fields {l : ℝ} (hl : 0 < l)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F J₀ →
    ∀ {S : Set E3},
      embedded_surface S → massStationary F S →
    ∃ (L Y : E3 → E3) (f : E3 → ℝ),
      let V := higherSurfaceV F S
      (∀ A : HigherFluxChart F S, ∀ᵐ z ∂(μ).restrict (S ∩ A.O), L z = A.L z ∧ Y z = A.Y z) ∧
      (∀ x ∈ S ∩ H, ∃ O : Set E3, IsOpen O ∧ x ∈ O ∧
        ∀ η : ℝ, higherLocalTest S O V f L Y η) ∧
      ∀ K ⊆ S ∩ H, IsCompact K →
        μ K < ⊤ ∧ MemLp L 2 ((μ).restrict K) ∧ MemLp Y 2 ((μ).restrict K) ∧ IntegrableOn f K μ ∧
        ∀ᵐ z ∂(μ).restrict K, 1 ≤ V z ∧ c * ‖L z‖ ^ 2 - M * V z ^ 2 ≤ ⟪Y z,L z⟫ ∧
          ‖Y z‖ ≤ M * (‖L z‖ + V z) ∧ -M * V z ^ 2 ≤ f z := by
  obtain ⟨c,M,hc,hM,h⟩ := higher_stationary_test hl hJ₀
  refine ⟨c,M,hc,hM,?_⟩
  intro F hb hh hf hell hjoint
    S hs hstat
  let I := S ∩ H
  choose A g ha hl' hy' hg' hbd ht using fun x : I => h hb hh hf hell hjoint hs hstat x.property.1 x.property.2
  have heven (x) (hx : x ∈ U) (z : E3) : F x (-z) = F x z := by
    simpa using hh x hx z (-1)
  have ho (i : I) : IsOpen (A i).O := isOpen_interior
  have hx (x : I) : x.val ∈ (A x).O := (ha x) ▸ (A x).mem
  obtain ⟨L,Y,f,hm⟩ := higher_match_fields A g hs (fun i j =>
    higher_match_three (A i) (A j) heven (hg' i) (hg' j) (ht i 0) (ht j 0))
  refine ⟨L,Y,f,?_,?_,?_⟩
  · intro B
    have hcover : S ∩ B.O ⊆ ⋃ i, (A i).O := by
      intro z hz
      have hz' : z ∈ I := by
        rw [B.image] at hz
        obtain ⟨y,hy,rfl⟩ := hz
        exact (B.graph y (ball_subset_ball B.hrR.le hy)).2.2.2.2.1
      exact mem_iUnion.mpr ⟨⟨z,hz'⟩,hx ⟨z,hz'⟩⟩
    refine ae_restrict_of_open_cover ho hcover fun i => ?_
    have hs₁ : (S ∩ B.O) ∩ (A i).O ⊆ S ∩ (A i).O := fun _ hz => ⟨hz.1.1,hz.2⟩
    have hs₂ : (S ∩ B.O) ∩ (A i).O ⊆ (S ∩ (A i).O) ∩ (S ∩ B.O) :=
      fun _ hz => ⟨hs₁ hz,hz.1⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs₁ (hm i),
      ae_restrict_of_ae_restrict_of_subset hs₂ ((A i).agree B heven)] with z hz hz'
    exact ⟨hz.1.trans hz'.1,hz.2.1.trans hz'.2⟩
  · intro x hxi
    let i : I := ⟨x,hxi⟩
    exact ⟨(A i).O,ho i,hx i,fun η => (ht i η).congr (ho i) ((hm i).mono fun _ hz =>
      ⟨hz.1.symm,hz.2.1.symm,hz.2.2.symm⟩)⟩
  intro K hk hK
  refine higher_compact_fields A hK (hk.trans inter_subset_left)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hk hz⟩,hx ⟨z,hk hz⟩⟩) ?_
  intro i
  refine ⟨MemLp.ae_eq ((hm i).mono fun _ hz => hz.1.symm) (hl' i),
    MemLp.ae_eq ((hm i).mono fun _ hz => hz.2.1.symm) (hy' i),
    (hg' i).congr_fun_ae ((hm i).mono fun _ hz => hz.2.2.symm),?_⟩
  filter_upwards [hbd i,hm i] with z hz hz'
  rwa [hz'.1,hz'.2.1,hz'.2.2]

end RemovableSingularityLean.OneSidedCurvature
