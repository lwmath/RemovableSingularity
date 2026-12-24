/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFixedEnd
import RemovableSingularityLean.IntrinsicFlux.FluxMovingEnd
import RemovableSingularityLean.IntrinsicFlux.FluxRadialRegular
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Rademacher

/-!
# The radial primitive up to the moving interface

§5. Angular differentiation on the fixed segment
is combined with the variation of the upper endpoint. The radial
component at the interface is multiplied by the stopping speed.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

/-- The radial primitive up to the terminal time. -/
@[expose] noncomputable def fluxPrimitiveAt (P : Q → Cov) (N : Q → E3) (a : ℝ)
    (T : ℝ → ℝ) (θ : ℝ) : ℝ := ∫ t in a..T θ, fluxRadialForm P N (t,θ)

/-- The difference between the outgoing and incoming boundary terms. -/
@[expose] noncomputable def fluxEndForm (P : Q → Cov) (N : Q → E3) (a : ℝ)
    (T : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (fluxAngularForm P N (T θ,θ) - fluxAngularForm P N (a,θ)) +
    fluxRadialForm P N (T θ,θ) * deriv T θ

theorem flux_primitive_deriv {P : Q → Cov} {N : Q → E3} {T : ℝ → ℝ}
    {a b c d : ℝ} {L K : ℝ≥0}
    (hP : LipschitzOnWith L P (Icc a b ×ˢ Icc c d))
    (hN : LipschitzOnWith L N (Icc a b ×ˢ Icc c d))
    (hn : ∀ z ∈ Icc a b ×ˢ Icc c d, ContDiffAt ℝ 1 N z)
    (hT : LipschitzOnWith K T (Icc c d)) (hm : MapsTo T (Icc c d) (Ioo a b)) :
    ∀ᵐ θ : ℝ, θ ∈ Ioo c d → HasDerivAt (fluxPrimitiveAt P N a T)
      (fluxEndForm P N a T θ - ∫ t in a..T θ, fluxSliceWedge P N t θ) θ := by
  obtain ⟨hr,hv⟩ := flux_radial_regular hP hn
  filter_upwards [flux_angular_ae hP,hT.ae_differentiableWithinAt_of_mem (μ := volume)]
    with θ hp ht hθ
  have hθ' := Ioo_subset_Icc_self hθ
  have hx := hm hθ'
  have hsub := Icc_subset_Icc (le_refl a) hx.2.le
  have hsub' := Set.prod_mono hsub (Subset.refl (Icc c d))
  have hd := ((ht hθ').differentiableAt (Icc_mem_nhds hθ.1 hθ.2)).hasDerivAt
  have hh := flux_fixed_end hx.1.le hθ (hP.mono hsub') (hN.mono hsub')
    (fun z hz => hn z (hsub' hz))
    ((hp hθ).mono fun _ h h' => h ⟨h'.1,h'.2.trans hx.2⟩)
    (fun t h => (hv _ (hsub (Ioo_subset_Icc_self h)) θ hθ).2)
  have he : ∀ᶠ z in 𝓝 (T θ,θ), ContinuousAt (fluxRadialForm P N) z := by
    filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds hx) (isOpen_Ioo.mem_nhds hθ)]
      with z hz
    exact hr.continuousAt (prod_mem_nhds (Icc_mem_nhds hz.1.1 hz.1.2)
      (Icc_mem_nhds hz.2.1 hz.2.2))
  have h := hh.add (flux_moving_end he hd)
  rw [fluxEndForm,sub_eq_neg_add,← add_assoc]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with φ hφ
  have hi (r) (hr' : r ∈ Ioo a b) :
      IntervalIntegrable (fun t => fluxRadialForm P N (t,φ)) volume a r := by
    apply ContinuousOn.intervalIntegrable_of_Icc hr'.1.le
    exact hr.comp (f := fun t => (t,φ)) (continuousOn_id.prodMk continuousOn_const)
      (fun _ hu => ⟨⟨hu.1,hu.2.trans hr'.2.le⟩,hφ⟩)
  exact (intervalIntegral.integral_add_adjacent_intervals (hi _ hx)
    ((hi _ hx).symm.trans (hi _ (hm hφ)))).symm

end RemovableSingularityLean.IntrinsicFlux
