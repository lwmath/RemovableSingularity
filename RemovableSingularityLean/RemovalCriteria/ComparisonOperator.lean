/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Coefficients of the comparison disk equation

§2 and §3. Use the entries of a moving frame as independent
parameters. This avoids differentiating on the space of frames. The
first jet enters the position and the unnormalized normal separately.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e₂" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Frame" => (Plane →L[ℝ] E3)

@[expose] noncomputable def comparisonA (F : E3 → E3 → ℝ) (h : ℝ) (n : E3) (i : Frame)
    (y : Plane) (u : ℝ) (p : Plane) (j k : Fin 2) : ℝ :=
  fderiv ℝ (fderiv ℝ (F (h • (i y + u • n)))) (n - i p) (i (e₂ j)) (i (e₂ k))

@[expose] noncomputable def comparisonB (F : E3 → E3 → ℝ) (h : ℝ) (n : E3) (i : Frame)
    (y : Plane) (u : ℝ) (p : Plane) : ℝ :=
  h * mixedNormalTrace F (h • (i y + u • n)) (n - i p)

theorem comparison_coefficients {F : E3 → E3 → ℝ} {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {x : Z} {h u : Z → ℝ} {n : Z → E3} {i : Z → Frame} {y p : Z → Plane}
    (hh : ContDiffAt ℝ 1 h x) (hn : ContDiffAt ℝ 1 n x) (hi : ContDiffAt ℝ 1 i x)
    (hy : ContDiffAt ℝ 1 y x) (hu : ContDiffAt ℝ 1 u x) (hp : ContDiffAt ℝ 1 p x)
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (h x • (i x (y x) + u x • n x), n x - i x (p x))) :
    (∀ j k, ContDiffAt ℝ 1 (fun z => comparisonA F (h z) (n z) (i z) (y z) (u z) (p z) j k) x) ∧
    ContDiffAt ℝ 1 (fun z => mixedNormalTrace F (h z • (i z (y z) + u z • n z))
      (n z - i z (p z))) x := by
  let J := fun z => (h z • (i z (y z) + u z • n z), n z - i z (p z))
  have hJ : ContDiffAt ℝ 1 J x :=
    (hh.smul ((hi.clm_apply hy).add (hu.smul hn))).prodMk (hn.sub (hi.clm_apply hp))
  have hc := (white_coefficients_smooth hF).comp (f := J) x hJ
  exact ⟨fun j k => (hc.fst.clm_apply (hi.clm_apply (contDiffAt_const (c := e₂ j)))).clm_apply
    (hi.clm_apply (contDiffAt_const (c := e₂ k))), hc.snd⟩

theorem comparison_planar_iff {F : E3 → E3 → ℝ} {n : E3}
    {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {a : Plane} {h : ℝ}
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : ContDiffAt ℝ 2 u a)
    (hh : ∀ y ∈ ball (0 : E3) 1, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (ha : h • (i a + u a • n) ∈ ball (0 : E3) 1) :
    let L := i.toContinuousLinearMap
    let D := fun z : E3 => ⟪n, z⟫ - u (L.adjoint z)
    graphEquationAt (fun y => F (h • y)) D n (i a + u a • n) ↔
      (∑ j, ∑ k, comparisonA F h n L a (u a) (gradient u a) j k *
        fderiv ℝ (fderiv ℝ u) a (e₂ j) (e₂ k)) =
        comparisonB F h n L a (u a) (gradient u a) := by
  intro L D
  have hc : ContDiff ℝ 2 (fun z : E3 × E3 => (h • z.1, z.2)) :=
    (contDiff_fst.const_smul h).prodMk contDiff_snd
  rw [white_planar_equation_iff (G := fun y => F (h • y)) hn hi hu]
  · dsimp only
    rw [mixedNormalTrace_dilate]
    rfl
  · filter_upwards [(continuous_const_smul h).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds ha)] with y hy
    exact hh _ hy
  · intro z hz
    exact ((hF _ ha z hz).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
      (g := Function.uncurry F) (f := fun z : E3 × E3 => (h • z.1, z.2))
      (i a + u a • n, z) hc.contDiffAt

end RemovableSingularityLean.RemovalCriteria
