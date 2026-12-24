/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.FoldSaddles
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Winding sum for the negative height

§3. Reverse the height and replace the leaf equation by
`-ℓ (-s) x`. The two signs cancel in its parameter derivative. The
fixed-leaf Hessian changes sign, preserving its determinant in
dimension two. The rim and surface critical sets are unchanged.
-/

public section

open Set Metric Filter Topology ContinuousMap NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

section

variable {S : Set E3} {p : E3} {u : E3 → ℝ} {R : ℝ}

local notation "B" => rim_critical S p R u
local notation "Z" => surface_critical S p R u

theorem surface_critical_neg : surface_critical S p R (-u) = Z := by
  ext x
  simp only [surface_critical, mem_ofPred_eq, fderiv_neg, _root_.neg_apply,
    neg_eq_zero]

theorem rim_critical_neg : rim_critical S p R (-u) = B := by
  ext x
  simp only [rim_critical, mem_ofPred_eq, fderiv_neg, _root_.neg_apply,
    neg_eq_zero]

end

variable {S : Set E3} {U : E3 × E3 → ℝ} {e : E3} {R t : ℝ}

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "u" => (fun x : E3 => U (x, e))
local notation "B" => rim_critical S 0 R u
local notation "Z" => surface_critical S 0 R u
local notation "Kneg" => (Set.ofPred fun x : E3 => x ∈ Z ∧ t ≤ (-u) x)

private theorem reflected_normal (U : E3 × E3 → ℝ) :
    sphereDiskNormal (-U) = -sphereDiskNormal U := by
  funext q
  change normalize (gradient (-(fun y : E3 => U (y, q.2))) q.1) = _
  simp only [gradient, fderiv_neg, map_neg, normalize_neg]
  rfl

private theorem reflected_rim {x : E3} (h : simple_spherical_rim_zero S R U e x) :
    simple_spherical_rim_zero S R (-U) e x := by
  obtain ⟨γ, a, hx, hc, hv, hm, hz, hd⟩ := h
  refine ⟨γ, a, hx, hc, hv, hm, ?_, ?_⟩
  · rw [reflected_normal, Pi.neg_apply, inner_neg_left, hz, neg_zero]
  · simp only [reflected_normal, Pi.neg_apply, inner_neg_left]
    change deriv (-(fun s => ⟪sphereDiskNormal U (γ s, e), deriv γ s⟫)) a ≠ 0
    rw [deriv.neg]
    exact neg_ne_zero.mpr hd

private theorem reflected_hessian (f : Plane → ℝ) (b : Module.Basis (Fin 2) ℝ Plane) :
    (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (-f)) 0 (b i) (b j)).det =
      (Matrix.of fun i j => fderiv ℝ (fderiv ℝ f) 0 (b i) (b j)).det := by
  have he : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ => fderiv_neg
  simp only [he, fderiv_neg, Matrix.det_fin_two, Matrix.of_apply,
    _root_.neg_apply, neg_mul_neg]

private theorem reflected_leaf {ℓ : ℝ → E3 → ℝ} {x : E3} {a : ℝ}
    (hc : ContDiffAt ℝ 1 (fun z : E3 × ℝ => ℓ z.2 z.1) (x, a))
    (hτ : fderiv ℝ (fun z : E3 × ℝ => ℓ z.2 z.1) (x, a) (0, 1) < 0)
    (hd : DifferentiableAt ℝ (fun z : E3 × ℝ => fderiv ℝ (ℓ z.2) z.1) (x, a)) :
    ContDiffAt ℝ 1 (fun z : E3 × ℝ => -ℓ (-z.2) z.1) (x, -a) ∧
    fderiv ℝ (fun z : E3 × ℝ => -ℓ (-z.2) z.1) (x, -a) (0, 1) < 0 ∧
    DifferentiableAt ℝ (fun z : E3 × ℝ => fderiv ℝ (-ℓ (-z.2)) z.1) (x, -a) := by
  let J := (ContinuousLinearMap.fst ℝ E3 ℝ).prod (-ContinuousLinearMap.snd ℝ E3 ℝ)
  let F := fun z : E3 × ℝ => ℓ z.2 z.1
  have he : J (x, -a) = (x, a) := Prod.ext rfl (neg_neg _)
  have hc' : ContDiffAt ℝ 1 F (J (x, -a)) := he.symm ▸ hc
  refine ⟨(hc'.comp (x, -a) J.contDiff.contDiffAt).neg, ?_, ?_⟩
  · have hJ := ((hc'.differentiableAt one_ne_zero).hasFDerivAt.comp (x, -a)
      J.hasFDerivAt).neg
    change fderiv ℝ (-(F ∘ J)) (x, -a) (0, 1) < 0
    rw [hJ.fderiv, _root_.neg_apply, ContinuousLinearMap.comp_apply, he,
      show J (0, 1) = -((0 : E3), (1 : ℝ)) from Prod.ext neg_zero.symm rfl, map_neg, neg_neg]
    exact hτ
  · simp only [fderiv_neg]
    have hd' : DifferentiableAt ℝ (fun z : E3 × ℝ => fderiv ℝ (ℓ z.2) z.1)
        (J (x, -a)) := he.symm ▸ hd
    exact (hd'.comp (x, -a) J.differentiableAt).neg

/-- The negative superlevel uses the original rim count and the saddles
at or below height `-t`. All leaf hypotheses refer to the original family. -/
theorem negative_folded_saddle_winding (hs : embedded_surface S) {ℓ : ℝ → E3 → ℝ}
    (h0 : (0 : E3) ∉ S) (hR : 0 < R) (hr : regular_radius S 0 R)
    (ht : regular_height S 0 R (-u) t) (hcompact : IsCompact (superlevel S 0 R (-u) t))
    (hu : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 u x)
    (hN : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 (sphereDiskNormal U) (x, e))
    (hoff : ∀ x ∈ Z, dist x 0 < R) (hb : (B).Finite) (hk : (Kneg).Finite)
    (hsimple : ∀ q ∈ B, simple_spherical_rim_zero S R U e q.val)
    (hgrad : ∀ x ∈ Z, gradient u x ≠ 0)
    (hgraph : ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, ℓ (u y) y = 0)
    (hℓ : ∀ x ∈ Z, ContDiffAt ℝ 2 (ℓ (u x)) x)
    (hc : ∀ x ∈ Z, ContDiffAt ℝ 1 (fun z : E3 × ℝ => ℓ z.2 z.1) (x, u x))
    (hτ : ∀ x ∈ Z, fderiv ℝ (fun z : E3 × ℝ => ℓ z.2 z.1) (x, u x) (0, 1) < 0)
    (hd : ∀ x ∈ Z, DifferentiableAt ℝ
      (fun z : E3 × ℝ => fderiv ℝ (ℓ z.2) z.1) (x, u x))
    (hhess : ∀ x ∈ Z, ∃ (n : E3) (φ : Plane → E3) (b : Module.Basis (Fin 2) ℝ Plane),
      normal_chart S x n φ ∧ (Matrix.of fun i j =>
        fderiv ℝ (fderiv ℝ (ℓ (u x) ∘ φ)) 0 (b i) (b j)).det < 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      let g := roundedCut (-u) t R δ
      let A := foldedCut S g
      Nonempty ((superlevel S 0 R (-u) t) ≃ₕ A) ∧
      ∃ (c : ℝ) (j : ℤ), 0 < c ∧
        outward_winding_sum A (foldedField hs g (-u) 1 c) j ∧
        j ≤ ((B).ncard : ℤ) - (Kneg).ncard := by
  have h := folded_saddle_winding (U := -U) (e := e) (t := t) hs
    (ℓ := fun a => -ℓ (-a)) h0 hR hr
  rw [show (fun x : E3 => (-U) (x, e)) = -u from rfl, surface_critical_neg,
    rim_critical_neg] at h
  have hleaf (x) (hx : x ∈ Z) := reflected_leaf (hc x hx) (hτ x hx) (hd x hx)
  refine h ht hcompact (fun x hx => (hu x hx).neg) ?_ hoff hb hk
    (fun q hq => reflected_rim (hsimple q hq)) ?_ ?_ ?_
    (fun x hx => (hleaf x hx).1) (fun x hx => (hleaf x hx).2.1)
    (fun x hx => (hleaf x hx).2.2) ?_
  · intro x hx
    rw [reflected_normal]
    exact (hN x hx).neg
  · intro x hx
    have hg : gradient (-u) x = -gradient u x := by
      rw [gradient, fderiv_neg, map_neg]
      rfl
    rw [hg]
    exact neg_ne_zero.mpr (hgrad x hx)
  · intro x hx
    filter_upwards [hgraph x hx] with y hy
    simp only [Pi.neg_apply, neg_neg, hy, neg_zero]
  · intro x hx
    rw [Pi.neg_apply, neg_neg]
    exact (hℓ x hx).neg
  · intro x hx
    obtain ⟨n, φ, b, hφ, hdet⟩ := hhess x hx
    refine ⟨n, φ, b, hφ, ?_⟩
    rw [Pi.neg_apply, neg_neg]
    exact (reflected_hessian (ℓ (u x) ∘ φ) b).trans_lt hdet

end RemovableSingularityLean.FiniteGenus
