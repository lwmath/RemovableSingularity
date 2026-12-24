/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVTrace
public import RemovableSingularityLean.LocalGeometry.SVDiv
public import RemovableSingularityLean.LocalGeometry.SVNewton
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Cancellation of normal variation fluxes

§2. Sum the mixed and Newton tensor divergences.
Both occur with the square of the normal speed as weight.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {u : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

private theorem sv_chain {A : E3 →L[ℝ] E3}
    (hc : ContDiffAt ℝ 2 X x) (hN : ContDiffAt ℝ 1 N x)
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    {B : E3 × E3 → E3 →L[ℝ] ℝ} (hB : ContDiffAt ℝ 1 B (X x,N x)) :
    ContDiffAt ℝ 1 (B ∘ Z) x ∧ ∀ i,
      ((D B (X x,N x)).comp ((ContinuousLinearMap.id ℝ E3).prod A)) (D X x (b i)) =
        D (B ∘ Z) x (b i) := by
  refine ⟨hB.comp x ((hc.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).prodMk hN), ?_⟩
  intro i
  have hd := (hc.differentiableAt (by decide)).hasFDerivAt.prodMk
    (hN.differentiableAt one_ne_zero).hasFDerivAt
  rw [((hB.differentiableAt one_ne_zero).hasFDerivAt.comp x hd).fderiv]
  change D B (X x,N x) (D X x (b i), A (D X x (b i))) = _
  rw [hT]
  rfl

theorem sv_grad_square (hu : ContDiff ℝ 1 u) :
    svGrad X (u * u) x = (2 * u x) • svGrad X u x := by
  have hd := (hu.differentiable one_ne_zero x).hasFDerivAt
  have h (i) : D (u * u) x (b i) = (2 * u x) * D u x (b i) := by
    rw [(hd.mul hd).fderiv]
    simp
    ring
  simp only [svGrad, h, Finset.smul_sum, smul_smul]

theorem sv_flux {A : E3 →L[ℝ] E3} {f : Fin 2 → E3}
    (hc : ContDiffAt ℝ 2 X x) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hz : A (N x) = 0)
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪N x, f i⟫ = 0)
    (hS : joCurvature F (X x,N x) f (fun i => A (f i)) = 0)
    (hu : ContDiff ℝ 1 u) :
    let H := ∑ i, ⟪f i, A (f i)⟫
    let K := H ^ 2 - ∑ i, ‖A (f i)‖ ^ 2
    let g := svGrad X u x
    let B := svB F (Z x)
    let C := svC F (Z x)
    let q := joQ F (Z x) f (fun i => A (f i))
    let L := D (D (Function.uncurry F)) (Z x) (N x,0) (N x,0)
    (∑ j, D (svWeight X (u * u) (svC F ∘ Z) j) x (b j)) +
      svNewton X N (u * u) (svB F ∘ Z) x =
    ρ x * (2 * u x * (C g + B (H • g - A g)) -
      u x ^ 2 * (q + L + 2 * H * C (N x) + K * B (N x))) := by
  intro H K g B C q L
  obtain ⟨hB, hdB⟩ := sv_chain hc hN hT (sv_fields hg).1
  obtain ⟨hC, hdC⟩ := sv_chain hc hN hT (sv_fields hg).2
  have hw : ContDiffAt ℝ 1 (u * u) x := (hu.mul hu).contDiffAt
  rw [sv_div_point hc hi hN hn ht hT hf htf hw hC hdC,
    sv_newton_point hc hi hN hn ht hT hA hz hf htf hw hB hdB]
  let d := fun v => (v, A v)
  have he : (∑ i, D (svC F) (X x,N x) (d (f i)) (f i)) =
      -q - L + (∑ i, D (svB F) (X x,N x) (d (f i)) (A (f i))) :=
    sub_eq_iff_eq_add.mp (sv_trace_C hg hh hn hf htf hA hz)
  have hb : (∑ i, D (svB F) (X x,N x) (d (f i)) (f i)) = -C (N x) :=
    sv_trace_B hg hn hf htf hS
  change ρ x * (C (svGrad X (u * u) x) + (u x * u x) *
    ((∑ i, D (svC F) (X x,N x) (d (f i)) (f i)) - H * C (N x))) +
    ρ x * (H * B (svGrad X (u * u) x) - B (A (svGrad X (u * u) x)) +
    (u x * u x) * (H * (∑ i, D (svB F) (X x,N x) (d (f i)) (f i)) -
      (∑ i, D (svB F) (X x,N x) (d (f i)) (A (f i))) - K * B (N x))) = _
  rw [he, hb, sv_grad_square hu]
  simp only [map_sub, map_smul, smul_eq_mul, g]
  ring

end RemovableSingularityLean.LocalGeometry
