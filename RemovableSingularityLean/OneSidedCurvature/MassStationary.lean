/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassIntrinsicCore
import RemovableSingularityLean.OneSidedCurvature.MassGraphBounds
import RemovableSingularityLean.OneSidedCurvature.MassScaleGraph
import RemovableSingularityLean.LocalGeometry.TangentScale
public import RemovableSingularityLean.OneSidedCurvature.MassPatch
import RemovableSingularityLean.OneSidedCurvature.PatchEquation
import RemovableSingularityLean.RemovalCriteria.WhiteDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform intrinsic curvature lower bound at stationary centers

§4. Apply the interior estimate to the rescaled tangent graph.
The normalized radius is fixed before choosing the surface, and the
compact set is only used to construct the graph.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry RemovalCriteria
open scoped ENNReal RealInnerProductSpace

local notation "B" => ball (0 : E3) 1

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Fix the radius before choosing any local integrand with this normalized
Hessian modulus. This lets the same radius work for rescaled charts. -/
theorem mass_core_of_modulus (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧
    ∀ {F : E3 → E3 → ℝ} {l : ℝ}, 0 < l →
    (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
    (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
    (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
    (∀ (q : E3) (t : ℝ), ‖q‖ < 1 / 4 → 0 < t → t < 1 / 4 →
      ∀ (m : E3) (j : Plane →ₗᵢ[ℝ] E3) (v : Plane → ℝ),
        let L := j.toContinuousLinearMap.adjoint
        let g := fun y => j y + v y • m
        let H := fun z : E3 => ⟪m, z⟫ - v (L z)
        ‖m‖ = 1 → (∀ w, ⟪m, w⟫ = 0 ↔ ∃ z, j z = w) →
        v 0 = 0 → fderiv ℝ v 0 = 0 →
        (∀ y ∈ ball 0 (1 / 2048), ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2 ∧ ‖g y‖ ≤ 1 ∧
          (∀ b c : Plane, ‖b‖ = 1 → ‖c‖ = 1 → |fderiv ℝ (fderiv ℝ v) y b c| ≤ 54) ∧
          graphEquationAt (fun z w => F (q + t • z) w) H m (g y)) →
        ∀ y ∈ ball 0 (1 / 2048 / 2),
          ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) 0‖ ≤ C * Real.sqrt ‖y‖) →
    ∀ {S K : Set E3} {p : E3},
        let Q := gapBaseCurvature S p
        embedded_surface S → massStationary F S → p ∈ S → ‖p‖ < 1 / 4 → 4 < Q →
        IsCompact K → K ⊆ S →
        (∀ x ∈ S, intrinsicEDist S p x ≤ ENNReal.ofReal (1 / (8 * Q)) →
          x ∈ K ∧ gapBaseCurvature S x ≤ 2 * Q) →
        ∀ x ∈ S, intrinsicEDist S p x ≤ ENNReal.ofReal (c / Q) →
          Q / 2 ≤ gapBaseCurvature S x := by
  let s : ℝ := 1 / 2048
  have hs : s ∈ Ioc (0 : ℝ) (1 / 16) := by norm_num [s, mem_Ioc]
  obtain ⟨c, hc, hc', _, hcore⟩ := mass_intrinsic_core hs.1 C
  refine ⟨c, hc, hc', ?_⟩
  intro F l hl hb hh hf hmod S K p Q hS hstat hp hp' hQ hK hKS hball
  have hq : 0 < Q := by linarith only [hQ]
  have ht := inv_pos.mpr hq
  have ht' : Q⁻¹ < 1 / 4 := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hQ
  let r := 1 / (8 * Q)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < 8 * Q)).mpr (by linarith only [hQ])
  have hub (x : E3) (hx : x ∈ S) (hd : intrinsicEDist S p x ≤ ENNReal.ofReal r) :=
    (hball x hx hd).2
  obtain ⟨i, u, hu⟩ := exists_uniform_tangent_disk hS hp hK hKS hr hr' (C := 1) zero_le_one
    (fun x hx hd => (hball x hx hd.le).1) (fun x hx hd => by
      unfold r
      rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 8 * Q), mul_one]
      exact (hub x hx hd.le).trans (by linarith only [hq]))
  have hrad : tangentFraction 1 * r = s / Q := by
    unfold r
    rw [div_mul_eq_div_div, ← mul_div_assoc]
    norm_num [s, tangentFraction]
  rw [hrad] at hu
  obtain ⟨hn, ho, h0, hd, hc2, hdu, _, P, _, hP, hG, _⟩ := hu
  obtain ⟨v, hi, hv0, hdv, hv⟩ := mass_scale_graph (S := S) (p := p) (s := s)
    (i := i) (P := P) (u := u) hq hn ho h0 hd hc2 hdu hP (fun a ha =>
      ⟨(hG a ha).1, (hG a ha).2.1, (hG a ha).2.2.2.1⟩)
  have hbounds := mass_graph_bounds (p := p) (i := i) (u := v) (s := s)
    hS hq (by norm_num [s]) hn hi hv0 hub (fun y hy =>
      ⟨(hv y hy).1, (hv y hy).2.1, (hv y hy).2.2.1⟩)
  refine hcore (i := i) (u := v) hS hp hq hn hi hv0 hdv ?_ ?_
  · intro y hy
    obtain ⟨hc2', _, hm, hproj, hinv⟩ := hv y hy
    exact ⟨hc2', hm, hproj, hinv, (hbounds y hy).2⟩
  · refine hmod p Q⁻¹ hp' ht ht' (gapBaseNormal S p p) i v hn hi hv0 hdv ?_
    intro y hy
    obtain ⟨hc2', hsl, hm, hproj, hinv⟩ := hv y hy
    obtain ⟨hpos, hhess⟩ := hbounds y hy
    refine ⟨hc2', hsl, hpos, hhess, ?_⟩
    have hx : p + Q⁻¹ • (i y + v y • gapBaseNormal S p p) ∈ B := by
      refine mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt ?_)
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      linarith only [hp', ht', mul_le_of_le_one_right ht.le hpos]
    obtain ⟨W,hW,hxW,hw⟩ := hstat _ ⟨hm,hx⟩
    refine white_scalar_equation_on hl hb hh (fun z hz w hw => (hf z hz w hw).of_le (by norm_num))
      hS hW hw hxW ht hn hi hc2' hx ?_ hproj hinv
    exact (isOpen_ball.eventually_mem hy).mono fun z hz => (hv z hz).2.2.1

/-- At every selected center the curvature stays above half its
central value on a closed intrinsic disk of uniform relative radius. -/
theorem mass_stationary_core {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧
      ∀ {S K : Set E3} {p : E3},
        let Q := gapBaseCurvature S p
        embedded_surface S → massStationary F S → p ∈ S → ‖p‖ < 1 / 4 → 4 < Q →
        IsCompact K → K ⊆ S →
        (∀ x ∈ S, intrinsicEDist S p x ≤ ENNReal.ofReal (1 / (8 * Q)) →
          x ∈ K ∧ gapBaseCurvature S x ≤ 2 * Q) →
        ∀ x ∈ S, intrinsicEDist S p x ≤ ENNReal.ofReal (c / Q) →
          Q / 2 ≤ gapBaseCurvature S x := by
  let s : ℝ := 1 / 2048
  have hs : s ∈ Ioc (0 : ℝ) (1 / 16) := by norm_num [s, mem_Ioc]
  obtain ⟨C, _, hmod⟩ := white_interior_modulus hl hh hf hell s hs
  obtain ⟨c,hc,hc',hcore⟩ := mass_core_of_modulus C
  exact ⟨c,hc,hc',hcore hl hb hh hf hmod⟩

end RemovableSingularityLean.OneSidedCurvature
