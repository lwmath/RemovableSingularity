/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxIncrementIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Variation of the radial primitive on a fixed interval

§5. Angular differentiation produces the negative
exterior derivative and the two tangential boundary terms. Only
the angular derivative of the covector is needed almost everywhere.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

/-- Angular component of the pulled back form P dN. -/
@[expose] noncomputable def fluxAngularForm (P : Q → Cov) (N : Q → E3) (q : Q) : ℝ :=
  P q (deriv (fun φ => N (q.1,φ)) q.2)

theorem flux_fixed_end {P : Q → Cov} {N : Q → E3} {a b c d θ : ℝ} {L : ℝ≥0}
    (hab : a ≤ b) (hθ : θ ∈ Ioo c d)
    (hP : LipschitzOnWith L P (Icc a b ×ˢ Icc c d))
    (hN : LipschitzOnWith L N (Icc a b ×ˢ Icc c d))
    (hreg : ∀ z ∈ Icc a b ×ˢ Icc c d, ContDiffAt ℝ 1 N z)
    (hp : ∀ᵐ t : ℝ, t ∈ Ioo a b → DifferentiableAt ℝ (fun φ => P (t,φ)) θ)
    (hc : ∀ t ∈ Ioo a b, ContinuousAt (fun φ => deriv (fun u => N (u,φ)) t) θ) :
    HasDerivAt (fun φ => ∫ t in a..b, fluxRadialForm P N (t,φ))
      (-(∫ t in a..b, fluxSliceWedge P N t θ) +
        (fluxAngularForm P N (b,θ) - fluxAngularForm P N (a,θ))) θ := by
  have hθ' := Ioo_subset_Icc_self hθ
  have hn (t) (ht : t ∈ Icc a b) : DifferentiableAt ℝ (fun φ => N (t,φ)) θ :=
    ((hreg (t,θ) ⟨ht,hθ'⟩).comp θ (f := fun φ => (t,φ))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  have hrad (φ) (hφ : φ ∈ Icc c d) (t) (ht : t ∈ Icc a b) :
      ContDiffAt ℝ 1 (fun u => N (u,φ)) t :=
    (hreg (t,φ) ⟨ht,hφ⟩).comp t (f := fun u => (u,φ)) (contDiffAt_id.prodMk contDiffAt_const)
  have hL (φ) (hφ : φ ∈ Icc c d) : LipschitzOnWith (L*1) (fun u => P (u,φ)) (Icc a b) :=
    hP.comp (LipschitzWith.prodMk_right φ).lipschitzOnWith
      (fun _ hx => ⟨hx,hφ⟩ : MapsTo (fun u => (u,φ)) (Icc a b) (Icc a b ×ˢ Icc c d))
  have hchg (φ) (hφ : φ ∈ Icc c d) := flux_radial_change (P := P) (N := N) (θ := θ)
    (φ := φ) hab (hL θ hθ') (hL φ hφ) (hrad θ hθ') (hrad φ hφ)
  have hinc := flux_increment_integral hab hθ hP hN (fun φ hφ => (hchg φ hφ).1) hp
    (fun t ht => hn t (Ioo_subset_Icc_self ht)) hc
  have hval (t) (ht : t ∈ Icc a b) :
      HasDerivAt (fun φ => P (t,θ) (N (t,φ) - N (t,θ))) (fluxAngularForm P N (t,θ)) θ :=
    (P (t,θ)).hasFDerivAt.comp_hasDerivAt θ ((hn t ht).hasDerivAt.sub_const (N (t,θ)))
  refine ((hinc.add ((hval b (right_mem_Icc.mpr hab)).sub
    (hval a (left_mem_Icc.mpr hab)))).add_const
      (∫ t in a..b, fluxRadialForm P N (t,θ))).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with φ hφ
  exact sub_eq_iff_eq_add.mp (hchg φ hφ).2

end RemovableSingularityLean.IntrinsicFlux
