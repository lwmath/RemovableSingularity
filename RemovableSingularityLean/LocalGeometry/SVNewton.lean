/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVNewtonDeriv
import RemovableSingularityLean.LocalGeometry.SVNewtonCancel
import RemovableSingularityLean.LocalGeometry.SVNewtonTrace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum

/-!
# Newton tensor term in the normal second variation

§2. On a C² patch the shape operator can be merely
continuous. Evaluate its flux divergence using the weak normal
commutator, avoiding all derivatives of the shape operator.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {X N : Plane → E3} {x : Plane} {w : Plane → ℝ} {B : Plane → E3 →L[ℝ] ℝ}
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

/-- Weak Newton divergence in an orthonormal tangent frame. The
covector derivative dB extends the chart derivative in the tangent
directions. The gradient g belongs to the scalar weight w. -/
theorem sv_newton_point {A : E3 →L[ℝ] E3} {f : Fin 2 → E3}
    {dB : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hc : ContDiffAt ℝ 2 X x)
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hz : A (N x) = 0)
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪N x, f i⟫ = 0)
    (hw : ContDiffAt ℝ 1 w x) (hB : ContDiffAt ℝ 1 B x)
    (hdB : ∀ i, dB (D X x (b i)) = D B x (b i)) :
    let H := ∑ i, ⟪f i, A (f i)⟫
    let g := ∑ i, D w x (b i) • Y₀ i x
    svNewton X N w B x = ρ x * (H * B x g - B x (A g) +
      w x * (H * (∑ i, dB (f i) (f i)) - (∑ i, dB (f i) (A (f i))) -
        (H ^ 2 - ∑ i, ‖A (f i)‖ ^ 2) * B x (N x))) := by
  intro H g
  obtain ⟨_, hy, hd⟩ := jo_dual hc hi.self_of_nhds ht.self_of_nhds
  let Γ := fun i j k => ⟪Y₀ j x, D (D X) x (b i) (b k)⟫
  have hΓ (i j k) : Γ i j k = Γ k j i := by
    unfold Γ
    rw [hc.isSymmSndFDerivAt (by norm_num) (b i) (b k)]
  have htN (i) : ⟪N x, D N x (b i)⟫ = 0 := by
    rw [← hT, ← hA, hz, inner_zero_left]
  have hU (k j i m) := sv_newton_deriv hc hi hN hn ht hw hB k j i (htN m)
  have he := sv_newton_cancel (ρ x) (w x) (B x (N x))
    (fun j => B x (Y₀ j x)) (fun i => D w x (b i))
    (fun i j => ⟪Y₀ i x, A (D X x (b j))⟫)
    (fun i j => dB (D X x (b i)) (Y₀ j x)) Γ hΓ
  have hs := sv_newton_trace hn ht.self_of_nhds hy hd hf htf hA hz
    (ρ x) (w x) (fun i => D w x (b i)) (B x) dB
  refine Eq.trans ?_ (he.trans hs)
  simp only [svNewton, hU, sv_weight_deriv hc hi hN hn ht hw hB]
  simp only [← hdB, ← hT]
  rfl

end RemovableSingularityLean.LocalGeometry
