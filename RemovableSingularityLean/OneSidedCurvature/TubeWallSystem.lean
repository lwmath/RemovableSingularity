/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.PatchEquation
public import RemovableSingularityLean.OneSidedCurvature.TubeWallGap
public import RemovableSingularityLean.OneSidedCurvature.TubeWallReference
import RemovableSingularityLean.OneSidedCurvature.TubeWallEquation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel

/-!
# The flux equation for the gap above a stationary reference graph

§4. Apply the flux identity to both graphs in the
same coordinates. The vertical feet lie in the region of
stationarity of the reference graph. The bounds hold on any
open projection domain on which the upper section is defined.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem tube_wall_system {F : E3 → E3 → ℝ} {l L : ℝ} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    (hl : 0 < l) (hL : 0 < L)
    (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hu : ∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L)
    (hell : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n u u)
    (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n,v⟫ = 0 ↔ ∃ z, i z = v)
    {S U : Set E3} {w : E3 → ℝ} {D : Set Plane} {u : Plane → E3}
    (ho : IsOpen U) (hu' : U ⊆ Ω) (hs : embedded_surface S) (hsub : S ⊆ U)
    (hstat : stationary F S U) (href : stationary F {y ∈ U | graphHeight n w y = 0} U)
    (hw : ∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪n,y⟫ • n))
    (hd : ∀ y ∈ U, ‖fderiv ℝ w (y - ⟪n,y⟫ • n)‖ ≤ 1)
    (hfoot : ∀ y ∈ S, y + (-graphHeight n w y) • n ∈ U)
    (hD : IsOpen D)
    (hg : ∀ y ∈ D, u y ∈ S ∧ i.toContinuousLinearMap.adjoint (u y) = y ∧
      u '' D ∈ 𝓝[S] (u y) ∧ ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2) :
    let a := fun y => ⟪n,u y⟫
    let b := fun y => w (i y)
    let g := a - b
    let G := fun j : Jet => F (i j.1 + j.2.1 • n) (n - i j.2.2)
    let X := wallFlux G a - wallFlux G b
    ∀ y ∈ D, g y = graphHeight n w (u y) ∧
    let p := gradient g y
    ContDiffAt ℝ 1 g y ∧ ContDiffAt ℝ 1 X y ∧
    ‖X y‖ ≤ 3 * L * (|g y| + ‖p‖) ∧
    l / 3 ^ 3 * ‖p‖ ^ 2 ≤ X y p + 3 * L * |g y| * ‖p‖ ∧
    |wallDiv X y| ≤ 3 * L * (|g y| + ‖p‖) := by
  intro a b g G X
  have hsplit (y) (hy : y ∈ D) : i y = u y - ⟪n,u y⟫ • n := by
    have h := white_projection_split hn hi (u y)
    rwa [(hg y hy).2.1] at h
  have heq (y) (hy : y ∈ D) : i y + a y • n = u y := by
    rw [hsplit y hy]
    exact sub_add_cancel _ _
  have href' (y) (hy : y ∈ D) : i y + w (i y) • n ∈ U := by
    have h := hfoot (u y) (hg y hy).1
    unfold graphHeight at h
    rw [← hsplit y hy,neg_sub,sub_smul] at h
    have h' : i y + w (i y) • n =
        u y + (w (i y) • n - ⟪n,u y⟫ • n) := by
      conv => lhs; lhs; rw [hsplit y hy]
      abel
    rwa [h']
  have ha (y) (hy : y ∈ D) : ContDiffAt ℝ 2 a y ∧ ‖fderiv ℝ a y‖ ≤ 2 := by
    have hc := (hg y hy).2.2.2.1
    refine ⟨(innerSL ℝ n).contDiff.contDiffAt.comp y hc,?_⟩
    have h := (innerSL ℝ n).hasFDerivAt.comp y (hc.differentiableAt (by decide)).hasFDerivAt
    change ‖fderiv ℝ ((innerSL ℝ n) ∘ u) y‖ ≤ 2
    rw [h.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hnorm : ‖innerSL ℝ n‖ = 1 := ((toDual ℝ E3).norm_map n).trans hn
    rw [hnorm,one_mul]
    exact (hg y hy).2.2.2.2
  have hi' (z) := (hi _).mpr ⟨z,rfl⟩
  have haS : let v := fun y => i y + a y • n
             ∀ y ∈ D, v y ∈ S ∧ v '' D ∈ 𝓝[S] (v y) := by
    intro v y hy
    have he : EqOn v u D := fun z hz => heq z hz
    rw [Set.image_congr he,he hy]
    exact ⟨(hg y hy).1,(hg y hy).2.2.1⟩
  obtain ⟨hs',hg'⟩ := tube_wall_reference ho hn hi hw hd hD href'
  have hu₁ := tube_wall_equation hl hb hh hf hs ho hsub hu' hstat hn hi' hD
    (fun y hy => (ha y hy).1) haS
  have hu₂ := tube_wall_equation hl hb hh hf hs' ho (fun _ hx => hx.1) hu' href hn hi' hD
    (fun y hy => (hg' y hy).1) (fun y hy => (hg' y hy).2.2)
  intro y hy
  refine ⟨?_,?_⟩
  · change ⟪n,u y⟫ - w (i y) = _
    rw [hsplit y hy]
    rfl
  · have hs₁ : i y + a y • n ∈ Ω := hu' (hsub (haS y hy).1)
    exact tube_wall_gap hl hL hh hf hu hell hn hi' (ha y hy).1 (hg' y hy).1 hs₁
      (hu' (href' _ hy)) (ha y hy).2 ((hg' y hy).2.1.trans one_le_two) (hu₁ y hy) (hu₂ y hy)


end RemovableSingularityLean.OneSidedCurvature
