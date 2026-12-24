/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarColumns
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Connected.Basic

/-!
# A common orientation for the polar fan

§5. In the frame of the prescribed normal the angular
column has a continuous, nonzero signed coefficient. Its sign is
constant on the connected strip, including across angular seams.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped RealInnerProductSpace

local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {S : Set E3} {A : Q → E3 × E3} {ν : E3 → E3} {d : ℝ}

private theorem flux_fan_columns (hs : embedded_surface S)
    (hA : MassFlowOn S A (Ioo 0 (2*d))) {q : Q} (hq : q.1 ∈ Ioo 0 (2*d))
    (hn : ContinuousWithinAt ν S (A q).1 ∧
      ∀ᶠ y in 𝓝[S] (A q).1, euclideanUnitNormal S y (ν y))
    (hj : let L := D (fun z => (A z).1) q
          0 < ‖L (0,1)‖ ∧ ⟪L (1,0),L (0,1)⟫ = 0) :
    let L := D (fun z => (A z).1) q
    let e := fluxOrientedFrame (ν (A q).1) (A q).2
    let J := ⟪L (0,1),e 1⟫
    L (1,0) = e 0 ∧ L (0,1) = J • e 1 ∧ |J| = ‖L (0,1)‖ := by
  have hx : (A q).1 ∈ S := (hA _ hq q.2).1.1
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs hx hn.1 hn.2
  have hcol := flux_polar_columns (g := g) (G := fun _ => q) hs hA isOpen_Ioo q 0 hj.1
  have hshift := flux_polar_shift (A := A) q 0
  simp only [PiLp.zero_apply, add_zero, Prod.mk.eta] at hcol hshift
  obtain ⟨_,hs₀,hs₁⟩ := hshift (hA _ hq q.2).2.fst
  obtain ⟨_,h₀,h₁,habs⟩ := hcol hq trivial hg hj.2 (real_inner_self_eq_norm_sq _)
  rw [he.self_of_nhdsWithin hx]
  exact ⟨hs₀.symm.trans h₀,hs₁.symm.trans h₁,habs⟩

theorem flux_fan_orientation (hs : embedded_surface S) (hA : MassFlowOn S A (Ioo 0 (2*d)))
    (hn : ∀ q : Q, q.1 ∈ Ioo 0 (2*d) → ContinuousWithinAt ν S (A q).1 ∧
      ∀ᶠ y in 𝓝[S] (A q).1, euclideanUnitNormal S y (ν y))
    (hj : ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      let L := D (fun z => (A z).1) q
      0 < ‖L (0,1)‖ ∧ ⟪L (1,0),L (0,1)⟫ = 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      let L := D (fun z => (A z).1) q
      let e := fluxOrientedFrame (ν (A q).1) (A q).2
      L (1,0) = e 0 ∧ L (0,1) = (ε * ‖L (0,1)‖) • e 1 ∧
        ⟪L (0,1),e 1⟫ = ε * ‖L (0,1)‖ := by
  let U := Ioo 0 (2*d) ×ˢ (univ : Set ℝ)
  let X := fun z => (A z).1
  let e := fun z => fluxOrientedFrame (ν (X z)) (A z).2
  let J := fun q => ⟪D X q (0,1),e q 1⟫
  have hflow : ContinuousOn A U := fun q hq => (hA _ hq.1 q.2).2.continuousAt.continuousWithinAt
  have hm : MapsTo X U S := fun z hz => (hA _ hz.1 z.2).1.1
  have hnorm : ContinuousOn (ν ∘ X) U :=
    fun q hq => (hn q hq.1).1.comp (f := X) (hflow.fst q hq) hm
  have he : ContinuousOn (fun q => e q 1) U :=
    (tubeCrossL.continuous.comp_continuousOn hnorm).clm_apply hflow.snd
  have hL : ContinuousOn (fun q => D X q (0,1)) U := fun q hq =>
    (((hA _ hq.1 q.2).2.fst.continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hJ : ContinuousOn J U := hL.inner he
  have hne (q) (hq : q ∈ U) : J q ≠ 0 := by
    apply abs_pos.mp
    exact (hj q hq.1).1.trans_eq (flux_fan_columns hs hA hq.1 (hn q hq.1) (hj q hq.1)).2.2.symm
  have hU : IsPreconnected U := isPreconnected_Ioo.prod isPreconnected_univ
  obtain ⟨ε,hε,hsgn⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ q ∈ U, J q = ε * |J q| := by
    rcases hU.mapsTo_Ioi_or_Iio hJ hne with h | h
    · refine ⟨1,Or.inl rfl,fun q hq => ?_⟩
      rw [one_mul, abs_of_pos (h hq)]
    refine ⟨-1,Or.inr rfl,fun q hq => ?_⟩
    rw [neg_one_mul, abs_of_neg (h hq), neg_neg]
  refine ⟨ε,hε,?_⟩
  intro q hq
  obtain ⟨h₀,h₁,ha⟩ := flux_fan_columns hs hA hq (hn q hq) (hj q hq)
  have h : J q = ε * ‖D X q (0,1)‖ :=
    (hsgn q ⟨hq,mem_univ _⟩).trans (congrArg (ε * ·) ha)
  exact ⟨h₀,h₁.trans (congrArg (· • e q 1) h),h⟩

end RemovableSingularityLean.IntrinsicFlux
