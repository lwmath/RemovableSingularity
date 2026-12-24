/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightTangent
public import RemovableSingularityLean.Weights.BandJacobiProduct

/-!
# The weighted height term in the edge identity

§6. These are pointwise contractions on supplied
second derivative columns B. The first derivatives and the coefficients
are evaluated on the moving intersection family.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {F : E3 → E3 → ℝ} {ν : E3} {e A : Fin 2 → E3} {W : E3 → ℝ}
  {k : ℝ → ℝ} {θ J L : ℝ}

/-- The scaled relative Jacobi residual for the supplied Hessian columns. -/
@[expose] noncomputable def bandHeightResidual (F : E3 → E3 → ℝ)
    (x ν : E3) (e A : Fin 2 → E3) (h : E3 → ℝ) (B : Fin 2 → E3) : ℝ :=
  ‖x‖^2 * joJacobi F (x,ν) e A (h x) (bandTangent ν h x) B / h x

/-- The product rule contraction for the flux of one weighted log height. -/
@[expose] noncomputable def bandProductTrace (F : E3 → E3 → ℝ)
    (x ν : E3) (e A : Fin 2 → E3) (h c : E3 → ℝ) (B : Fin 2 → E3) : ℝ :=
  let g := bandTangent ν h x
  let v := bandTangent ν c x;
  -(‖x‖^2) * joDiv F (x,ν) e A ((c x / h x) • g)
    (fun j => (c x / h x) • B j + ((⟪v,e j⟫ / h x - c x * ⟪g,e j⟫ / (h x)^2) • g))

theorem band_product_trace (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) (hn : ‖ν‖ = 1)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪ν,e i⟫ = 0)
    (hf : bandFrame S M δ i x p n s a) (hx : 0 < ‖x‖)
    {y : ℝ} (hy : y ∈ s) (hne : y ≠ 0) (c : E3 → ℝ) (B : Fin 2 → E3) :
    let h := bandHeight p a y
    let Y := bandRaise x (bandHeightForm p a x y)
    let P := joP F (x,ν)
    bandProductTrace F x ν e A h c B =
      c x * (‖x‖^2 * joQ F (x,ν) e A + P Y Y - bandHeightResidual F x ν e A h B) -
        P Y (bandRaise x (fderiv ℝ c x)) := by
  intro h Y P
  obtain ⟨hp,_,hY⟩ := band_height_tangent hf hx hy hne ν
  have h₁ : ⟪ν,bandTangent ν h x⟫ = 0 := tube_proj_tangent hn _
  have h₂ : ⟪ν,bandTangent ν c x⟫ = 0 := tube_proj_tangent hn _
  have hv : ‖x‖ • bandTangent ν c x = svProj ν (bandRaise x (fderiv ℝ c x)) :=
    (map_smul (svProj ν) ‖x‖ ((toDual ℝ E3).symm (fderiv ℝ c x))).symm
  refine (band_jacobi_product (A := A) (B := B) hg hn he ht h₁ h₂ hp (c x)).trans ?_
  rw [hY,hv,band_tangent_pair hg hh,band_tangent_pair hg hh]
  rfl

end RemovableSingularityLean.Weights
