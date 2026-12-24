/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOTranslateDeriv
import RemovableSingularityLean.LocalGeometry.JOTranslateReduce
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum

/-!
# Pointwise form of the translation commutator

§2. The two derivatives of the normal that would occur
in a classical computation have been moved onto C¹ test fields.
The remaining identity only uses first derivatives of the normal.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {φ : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

theorem jo_translate_point {A : E3 →L[ℝ] E3} {f : Fin 2 → E3}
    (hc : ContDiffAt ℝ 2 X x) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x, N x))
    (hh : ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hz : A (N x) = 0)
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪N x, f i⟫ = 0)
    (hS : joCurvature F (Z x) f (fun i => A (f i)) = 0) (a : E3) (hφ : ContDiff ℝ 1 φ) :
    let s := joWeight X a φ
    let G := fun j y => s j y * joH F (Z y)
    let U := fun j i y => s j y • joP F (Z y) (Y₀ i y)
    let B := fun i => A (f i)
    (∑ j, (D (G j) x (b j) + ∑ i,
      (D (U j i) x (b j) (D N x (b i)) - D (U j i) x (b i) (D N x (b j))))) =
      ρ x * φ x * (joQ F (Z x) f B * ⟪a, N x⟫ - joR F (Z x) f B a) -
        ρ x * ∑ i, D φ x (b i) * joP F (Z x) (Y₀ i x) (A a) := by
  intro s G U B
  obtain ⟨_, hy, hd⟩ := jo_dual hc hi.self_of_nhds ht.self_of_nhds
  let Γ := fun i j k => ⟪Y₀ j x, D (D X) x (b i) (b k)⟫
  have hΓ (i j k) : Γ i j k = Γ k j i := by
    unfold Γ
    rw [hc.isSymmSndFDerivAt (by norm_num) (b i) (b k)]
  have he := jo_translate_reduce hn ht.self_of_nhds hy hd hf htf hg hh hA hz hS
    a (ρ x) (φ x) (fun i => D φ x (b i)) Γ hΓ
  have hW := jo_weight_smooth hc hi.self_of_nhds ht.self_of_nhds a hφ
  have h1 j := jo_translate_h hc hN hg (hW j) j
  have h2 j := jo_translate_p hc hi hN hn ht hg hh.self_of_nhds (hW j)
  simp only [G, U, s, h1, h2, jo_weight_deriv hc hi hN hn ht a hφ, ← hT]
  exact he

end RemovableSingularityLean.LocalGeometry
