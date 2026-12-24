/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandProductTrace
public import RemovableSingularityLean.Weights.BandLabelMass
import Mathlib.Tactic.Ring

/-!
# Summing the height contributions in one frame

§6. The exact residual is averaged with the
same operator as the squared log gradients.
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

theorem band_trace_sum (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) (hn : ‖ν‖ = 1)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪ν,e i⟫ = 0)
    (hf : bandFrame S M δ i x p n s a) (hx : 0 < ‖x‖)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hk : Continuous k) (hi : Integrable k) (hs : Function.support k ⊆ Iic L)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (hT : 0 < T) (hk0 : ∀ v, 0 ≤ k v)
    (A : Fin 2 → E3) (B : ℝ → Fin 2 → E3) :
    let c := bandLabelAverage s W p n a k θ T
    let h := bandHeight p a
    let P := joP F (x,ν)
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let m := fun y => bandMass W (p x) (n x) (a y x)
    let av := fun D : ℝ → ℝ => ∫ u, bandA k θ s 0 (fun y => a y x) m T D u ∂biasMeasure
    let R := fun y => bandHeightResidual F x ν e A (h y) (B y)
    (∑ y ∈ s with y ≠ 0, bandProductTrace F x ν e A (h y) (c y) (B y)) =
      av (fun y => P (Y y) (Y y)) + av (fun _ => 1) * (‖x‖^2 * joQ F (x,ν) e A) -
      av R + ∑ y ∈ s with y ≠ 0, -P (Y y) (bandRaise x (fderiv ℝ (c y) x)) := by
  intro c h P Y m av R
  have hav (D : ℝ → ℝ) : av D = ∑ y ∈ s with y ≠ 0, c y x * D y :=
    (band_label_sum hf hw hk hi hs hone hθ hT hk0 D).symm
  rw [hav,hav,hav,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hy
  have hu := band_product_trace (A := A) hg hh hn he ht hf hx hy hne (c y) (B y)
  refine hu.trans ?_
  dsimp only [R,h,P,Y]
  ring

end RemovableSingularityLean.Weights
