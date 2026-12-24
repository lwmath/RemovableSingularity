/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrame
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exact surface recurrence on the count domains

§6. Use the genuine differential at each intersection
and the logarithm of its absolute physical separation. The terminal
term has a positive sign. Projection errors are estimated separately.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}

theorem band_surface_rec (hs : embedded_surface S) (hx : x ∈ countDomain S M δ (i+1))
    (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ y ∈ countDomain S M δ i, 0 < W y)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hθ : 0 < θ) (hJ : 0 < J) (hk : Continuous k)
    (hsupp : Function.support k ⊆ Icc (-1) 1) (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (hz : 0 < countNormalizer U W (countPhi S W k θ (δ (i+1)*M) J) c) :
    let L := δ (i+1)*M
    let V := fun y => bandHitForm S W (bandHit p n a y) x
    let Y := bandHeightForm p a x
    let g := scaledKernel k L J
    let T := bandLength L
    let b := fun y => a y x
    let m := fun y => bandMass W (p x) (n x) (b y)
    let F := countWeight U W (countPhi S W k θ L J) c
    let I := ∫ u, bandH g θ s b m T (fun y => bandRaise x (V y) - θ • bandR S x) u ∂biasMeasure
    let D := ∫ u, bandA g θ s 0 b m T (fun y => bandRaise x (Y y)) u ∂biasMeasure
    let K := ∫ u, bandTerminal g θ s b m T u ∂biasMeasure
    bandZ S F ((1-c)*θ) x = bandZ S W θ x - c • I + (c*θ) • D + (c*θ*K) • bandR S x := by
  obtain ⟨hpx,hpc,hmem,he,hd,_,hsign,hi,_,ha,hzero,hc,hcov⟩ := hf
  have hinj : Set.InjOn (fun y => a y x) s :=
    fun y hy b hb h => (ha y hy).symm.trans (h.trans (ha b hb))
  obtain ⟨hm,hv⟩ := band_hit_deriv hs hc hw hreg
  have h0 : 0 < ‖p x‖ := by rw [hpx]; exact hx.1.2.1
  have hr := hpc.norm ℝ (norm_pos_iff.mp h0)
  refine band_vector_rec hs hpx hmem he hd hθ hJ hk hsupp hn hone hi hinj hzero hcov
    hm (fun y hy => (hc y hy).1.continuousAt) (hr.continuousAt.eventually (lt_mem_nhds h0))
    ((hr.log h0.ne').differentiableAt one_ne_zero).hasFDerivAt hv
    (Y := bandHeightForm p a x) ?_ hsign hz
  intro y hy hy0
  have hne := (ha y hy).trans_ne hy0
  exact ((((hc y hy).1.abs hne).mul hr).log
    (mul_ne_zero (abs_ne_zero.mpr hne) h0.ne')).differentiableAt one_ne_zero |>.hasFDerivAt

end RemovableSingularityLean.Weights
