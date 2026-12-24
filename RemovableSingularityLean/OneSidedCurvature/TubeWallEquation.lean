/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLFlux
public import RemovableSingularityLean.OneSidedCurvature.PatchEquation
import RemovableSingularityLean.RemovalCriteria.WhitePlanar
import RemovableSingularityLean.LocalGeometry.LogGapTangential

/-!
# Flux equation on an open horizontal graph

§4. At each graph point relative openness gives the
local inverse by horizontal projection. Apply the scalar equation
on the stationary patch and express it in divergence form on the
given planar domain.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : E3) 1

theorem tube_wall_equation {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    {S U : Set E3} (hs : embedded_surface S) (ho : IsOpen U) (hsub : S ⊆ U)
    (hu : U ⊆ B) (hstat : stationary F S U) {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,i w⟫ = 0)
    {D : Set Plane} {u : Plane → ℝ} (hD : IsOpen D) (hc : ∀ y ∈ D, ContDiffAt ℝ 2 u y)
    (hS : let g := fun y => i y + u y • n
          ∀ y ∈ D, g y ∈ S ∧ g '' D ∈ 𝓝[S] (g y)) :
    let L := fun p : Plane × ℝ × Plane => F (i p.1 + p.2.1 • n) (n - i p.2.2)
    let J := fun z => (z,u z,gradient u z)
    ∀ y ∈ D, (∑ k, fderiv ℝ (fun z => fderiv ℝ L (J z) (0,0,e k)) y (e k)) =
      fderiv ℝ L (J y) (0,1,0) := by
  intro L J y hy
  let g := fun z => i z + u z • n
  let Q := i.toContinuousLinearMap.adjoint
  have hj (w) : ⟪n,w⟫ = 0 ↔ ∃ z, i z = w := by
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_right,← gap_frame_range hn hi]
    rfl
  have hQ (z) : Q (g z) = z := by
    apply i.injective
    rw [show i (Q (g z)) = _ from white_projection_split hn hj (g z)]
    simp [g,inner_add_right,hi,real_inner_smul_right,hn]
  have hg : ∀ᶠ z in 𝓝 y, g z ∈ S := (hD.eventually_mem hy).mono fun z hz => (hS z hz).1
  have hinv : ∀ᶠ z in 𝓝 (g y), z ∈ S → g (Q z) = z := by
    filter_upwards [mem_nhdsWithin_iff_eventually.mp (hS y hy).2] with z hz hmem
    obtain ⟨a,_,he⟩ := hz hmem
    change g a = z at he
    rw [← he,hQ]
  have hyU : g y ∈ U := hsub (hS y hy).1
  have hyB := hu hyU
  have h₂ := fun z hz v hv => (hf z hz v hv).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  have he := white_scalar_equation_on (p := 0) (ℓ := 1) (n := n) (i := i) (a := y) (u := u)
    hl hb hh h₂ hs ho (hstat.mono sdiff_subset)
  simp only [one_smul,zero_add] at he
  have hhom : ∀ᶠ z in 𝓝 (g y), ∀ v : E3, ∀ t : ℝ, F z (t • v) = |t| * F z v :=
    (isOpen_ball.eventually_mem hyB).mono fun z hz => hh z hz
  have hp := white_planar_equation (G := F) hn hj (hc y hy) hhom (h₂ _ hyB)
    (he hyU one_pos hn hj (hc y hy) hyB hg (hQ y) hinv)
  have hflux := graphbound_density_equation (q := 0) (t := 1) hh hf hn hi (hc y hy)
    (by simpa only [one_smul,zero_add] using hyB)
  simp only [one_smul,zero_add,one_mul] at hflux
  exact hflux.mpr hp

end RemovableSingularityLean.OneSidedCurvature
