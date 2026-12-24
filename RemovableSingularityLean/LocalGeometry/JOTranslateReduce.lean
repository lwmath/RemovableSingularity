/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOTranslateSource
import RemovableSingularityLean.LocalGeometry.JOTranslateCancel
import Mathlib.Tactic.Ring

/-!
# Reduction to the translation identity

§2. Combine the stationary trace, horizontal forcing and
the two reciprocal-frame cancellations in the translated equation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

local notation "P₂" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {F : E3 → E3 → ℝ} {x n : E3} {T Y f : Fin 2 → E3}
    {A : E3 →L[ℝ] E3}
variable (hn : ‖n‖ = 1) (ht : ∀ i, ⟪n, T i⟫ = 0) (hy : ∀ i, ⟪n, Y i⟫ = 0)
    (hd : ∀ i j, ⟪Y i, T j⟫ = if i = j then 1 else 0)
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪n, f i⟫ = 0)

include hn ht hy hd hf htf in
theorem jo_translate_reduce (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hz : A n = 0)
    (hS : joCurvature F (x, n) f (fun i => A (f i)) = 0)
    (a : E3) (ρ p : ℝ) (dp : Fin 2 → ℝ)
    (G : Fin 2 → Fin 2 → Fin 2 → ℝ) (hs : ∀ i j k, G i j k = G k j i) :
    let P := joP F (x, n)
    let B := fun i => A (f i)
    let W := fun j => ⟪Y j, a⟫
    let s := fun j => ρ * p * W j
    let ds := fun i j =>
      (ρ * (∑ k, G i k k) * p + ρ * dp i) * W j +
        ρ * p * (-(∑ k, G i j k * W k) - ⟪Y j, A (T i)⟫ * ⟪a, n⟫)
    let L := fun k j i m => ds k j * P (Y i) (A (T m)) +
      s j * (D (joP F) (x, n) (T k, A (T k)) (Y i) (A (T m)) -
        ∑ l, G k i l * P (Y l) (A (T m)))
    (∑ j, (ds j j * joH F (x, n) + s j * D (joH F) (x, n) (T j, A (T j)) +
      ∑ i, (L j j i i - L i j i j))) =
      ρ * p * (joQ F (x, n) f B * ⟪a, n⟫ - joR F (x, n) f B a) -
        ρ * ∑ i, dp i * P (Y i) (A a) := by
  intro P B W s ds L
  have hc : joH F (x, n) + ∑ i, P (Y i) (A (T i)) = 0 := by
    rw [jo_dual_shape hn ht hy hd hf htf]
    exact hS
  have he := jo_translate_cancel ρ p ⟪a,n⟫ (joH F (x,n)) W dp
    (fun j => D (joH F) (x,n) (T j, A (T j)))
    (fun i j => P (Y i) (A (T j))) (fun i j => ⟪Y j,A (T i)⟫)
    G (fun j i k => D (joP F) (x,n) (T j,A (T j)) (Y i) (A (T k))) hs hc
  refine he.trans ?_
  have hw i : (∑ j, W j * P (Y i) (A (T j))) = P (Y i) (A a) := by
    have hu := congrArg (fun v => P (Y i) (A v)) (jo_dual_expand hn ht hy hd a)
    simpa only [W, map_sub, map_sum, map_smul, smul_eq_mul, hz, smul_zero, sub_zero] using hu
  have hsource := jo_translate_source hn ht hy hd hf htf hg hh A a
  dsimp only at hsource ⊢
  rw [hsource, jo_dual_square hn ht hy hd hf htf hA hz]
  simp only [hw, joQ, B, P]
  ring

end RemovableSingularityLean.LocalGeometry
