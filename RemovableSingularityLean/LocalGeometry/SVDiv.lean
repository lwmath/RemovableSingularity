/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVNewtonField
public import RemovableSingularityLean.LocalGeometry.SVLipBase
import RemovableSingularityLean.LocalGeometry.JOTranslateTrace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Divergence of the mixed flux in the normal variation

§2. The derivative of the area cancels the tangential
connection terms in the derivative of the reciprocal frame.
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

private theorem sv_div_cancel (Γ : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hs : ∀ i j k, Γ i j k = Γ k j i) (a w c : ℝ) (p d q t : Fin 2 → ℝ) :
    (∑ j, ((a * (∑ k, Γ j k k) * w + a * d j) * p j +
      a * w * (q j - (∑ k, Γ j j k * p k) - t j * c))) =
    a * ((∑ j, d j * p j) + w * ((∑ j, q j) - (∑ j, t j) * c)) := by
  simp only [Fin.sum_univ_two, hs 0 1 1, hs 1 0 0]
  ring

theorem sv_div_point {A : E3 →L[ℝ] E3} {f : Fin 2 → E3}
    {B : Plane → E3 →L[ℝ] ℝ} {dB : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hc : ContDiffAt ℝ 2 X x) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪N x, f i⟫ = 0)
    (hu : ContDiffAt ℝ 1 u x) (hB : ContDiffAt ℝ 1 B x)
    (hdB : ∀ i, dB (D X x (b i)) = D B x (b i)) :
    (∑ j, D (svWeight X u B j) x (b j)) = ρ x * (B x (svGrad X u x) +
      u x * ((∑ i, dB (f i) (f i)) - (∑ i, ⟪f i, A (f i)⟫) * B x (N x))) := by
  obtain ⟨_, hy, hd⟩ := jo_dual hc hi.self_of_nhds ht.self_of_nhds
  let Γ := fun i j k => ⟪Y₀ j x, D (D X) x (b i) (b k)⟫
  have hΓ (i j k) : Γ i j k = Γ k j i := by
    unfold Γ
    rw [hc.isSymmSndFDerivAt (by norm_num) (b i) (b k)]
  let I : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
  rw [← jo_dual_trace hn ht.self_of_nhds hy hd hf htf dB]
  have hI : (∑ i, ⟪Y₀ i x, D N x (b i)⟫) = ∑ i, ⟪f i, A (f i)⟫ := by
    simp only [← hT]
    exact jo_dual_shape hn ht.self_of_nhds hy hd hf htf I A
  rw [← hI]
  simp only [sv_weight_deriv hc hi hN hn ht hu hB, hdB, svGrad, map_sum, map_smul, smul_eq_mul]
  exact sv_div_cancel Γ hΓ (ρ x) (u x) (B x (N x)) (fun j => B x (Y₀ j x))
    (fun j => D u x (b j)) (fun j => D B x (b j) (Y₀ j x))
    (fun j => ⟪Y₀ j x, D N x (b j)⟫)

end RemovableSingularityLean.LocalGeometry
