/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxEndTrace
import RemovableSingularityLean.IntrinsicFlux.FluxRadialLipschitz
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Boundary Stokes on a periodic polar domain

§5. A Lipschitz covector can include the squared
test function. The normal only needs one continuous derivative.
Integrate the radial primitive around the closed angle interval
to recover the interface integral minus the core integral.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

/-- The upper trace is evaluated along the actual moving endpoint. -/
@[expose] noncomputable def fluxTraceDifference (P : Q → Cov) (N : Q → E3)
    (a : ℝ) (T : ℝ → ℝ) (θ : ℝ) : ℝ :=
  P (T θ,θ) (deriv (fun φ => N (T φ,φ)) θ) - P (a,θ) (deriv (fun φ => N (a,φ)) θ)

theorem flux_polar_stokes {P : Q → Cov} {N : Q → E3} {T : ℝ → ℝ}
    {a b c d : ℝ} {L K : ℝ≥0}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hP : LipschitzOnWith L P (Icc a b ×ˢ Icc c d))
    (hN : LipschitzOnWith L N (Icc a b ×ˢ Icc c d))
    (hn : ∀ z ∈ Icc a b ×ˢ Icc c d, ContDiffAt ℝ 1 N z)
    (hT : LipschitzOnWith K T (Icc c d)) (hm : MapsTo T (Icc c d) (Ioo a b))
    (hseam : T c = T d) (he : ∀ t ∈ Icc a b, P (t,c) = P (t,d) ∧ N (t,c) = N (t,d)) :
    let W := fun θ => ∫ t in a..T θ, fluxSliceWedge P N t θ
    let B := fluxTraceDifference P N a T
    IntervalIntegrable W volume c d ∧ IntervalIntegrable B volume c d ∧
      (∫ θ in c..d, W θ) = ∫ θ in c..d, B θ := by
  intro W B
  let Ψ := fluxPrimitiveAt P N a T
  have hm' := hm.mono_right Ioo_subset_Icc_self
  obtain ⟨J,hJ⟩ := flux_radial_lipschitz hab hP hN hn hT hm'
  have hΨ : AbsolutelyContinuousOnInterval Ψ c d :=
    (show LipschitzOnWith J Ψ (uIcc c d) by rw [uIcc_of_le hcd]; exact hJ).absolutelyContinuousOnInterval
  have hp : Ψ c = Ψ d := by
    dsimp only [Ψ,fluxPrimitiveAt]
    rw [hseam]
    have ht := hm (right_mem_Icc.mpr hcd)
    refine intervalIntegral.integral_congr_Ioo_of_le ht.1.le ?_
    intro t h
    have h' : t ∈ Ioo a b := ⟨h.1,h.2.trans ht.2⟩
    have hh : (fun r => N (r,c)) =ᶠ[𝓝 t] (fun r => N (r,d)) :=
      (isOpen_Ioo.eventually_mem h').mono fun r hr => (he r (Ioo_subset_Icc_self hr)).2
    dsimp only [fluxRadialForm]
    rw [(he t (Ioo_subset_Icc_self h')).1,hh.deriv_eq]
  have hi := flux_end_integrable hab hcd hP hn hT hm'
  have h₁ : fluxEndForm P N a T =ᵐ[volume.restrict (uIoc c d)] B := by
    rw [uIoc_of_le hcd,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hT.ae_differentiableWithinAt_of_mem (μ := volume)] with θ hd hθ
    have hx := Ioo_subset_Icc_self hθ
    exact flux_end_form_eq P a ((hd hx).differentiableAt (Icc_mem_nhds hθ.1 hθ.2))
      ((hn (T θ,θ) ⟨hm' hx,hx⟩).differentiableAt one_ne_zero)
  have h₂ : (fun θ => B θ - deriv Ψ θ) =ᵐ[volume.restrict (uIoc c d)] W := by
    refine (h₁.symm.sub (Filter.EventuallyEq.refl _ (deriv Ψ))).trans ?_
    rw [uIoc_of_le hcd,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [flux_primitive_deriv hP hN hn hT hm] with θ hd hθ
    change fluxEndForm P N a T θ - deriv (fluxPrimitiveAt P N a T) θ = W θ
    rw [(hd hθ).deriv,sub_sub_cancel]
  have hb := hi.congr_ae h₁
  refine ⟨(hb.sub hΨ.intervalIntegrable_deriv).congr_ae h₂,hb,?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict h₂,
    intervalIntegral.integral_sub hb hΨ.intervalIntegrable_deriv,hΨ.integral_deriv_eq_sub,hp,
    sub_self,sub_zero]

end RemovableSingularityLean.IntrinsicFlux
