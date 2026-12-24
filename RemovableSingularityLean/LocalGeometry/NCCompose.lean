/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCComposeBase

/-!
# First-order expansion under right composition of flows

§2. The outer displacement is evaluated at the moving point
of the inner flow. Its spatial differential is also multiplied on
the right by the inner spatial differential. At zero that factor
is the identity, so the two first-order velocities add in C¹.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology
open scoped Manifold

local notation "I₃" => 𝓘(ℝ, E3)
local notation "D" => fderiv ℝ

variable {Y Z : E3 → E3} {Φ Ψ : ℝ → E3 → E3} {δ : ℝ}

private theorem nc_secant_chain (hY : ContDiff ℝ 1 Y) (hZ : ContDiff ℝ 1 Z)
    (h₀' : Ψ 0 = id) (t : ℝ) (x : E3)
    (hφ : ContDiff ℝ 1 (Φ t)) (hψ : ContDiff ℝ 1 (Ψ t)) :
    ncSecant (fun s => Φ s ∘ Ψ s) (Y + Z) (t,x) =
      ((ncSecant Φ Y (t,Ψ t x)).1 + (ncSecant Ψ Z (t,x)).1,
       (ncSecant Φ Y (t,Ψ t x)).2.comp (D (Ψ t) x) + (ncSecant Ψ Z (t,x)).2) := by
  by_cases ht : t = 0
  · subst t
    simp only [ncSecant, ↓reduceIte, h₀', id_eq, fderiv_id, ContinuousLinearMap.comp_id,
      Pi.add_apply, fderiv_add (hY.differentiable one_ne_zero x) (hZ.differentiable one_ne_zero x)]
  · simp only [ncSecant, ht, ↓reduceIte, Function.comp_apply,
      fderiv_comp _ (hφ.differentiable one_ne_zero _) (hψ.differentiable one_ne_zero _),
      Prod.smul_mk, Prod.mk_sub_mk, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, ← smul_add, sub_add_sub_cancel]
    refine Prod.ext rfl (ContinuousLinearMap.ext fun v => ?_)
    simp only [add_apply, sub_apply, smul_apply, ← smul_add, sub_add_sub_cancel]

/-- Joint first-order convergence in time and space, for both the
displacement and its spatial differential after composing two flows. -/
theorem nc_compose_secant (hY : ContDiff ℝ 1 Y) (hZ : ContDiff ℝ 1 Z)
    (hky : HasCompactSupport Y) (hkz : HasCompactSupport Z)
    (hδ : 0 < δ) (h₀ : Φ 0 = id) (h₀' : Ψ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (hg : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Ψ t x) Z (Ioo (-δ) δ)) (x : E3) :
    ContinuousAt (ncSecant (fun t => Φ t ∘ Ψ t) (Y + Z)) (0,x) := by
  have hφ := (nc_flow_jet hY hky hδ h₀ hf).1
  obtain ⟨hψ,hj⟩ := nc_flow_jet hZ hkz hδ h₀' hg
  have hI : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hJ := hj.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show ((0 : ℝ),x) ∈ Ioo (-δ) δ ×ˢ univ from ⟨hI,mem_univ _⟩))
  let p := fun u : ℝ × E3 => (u.1,Ψ u.1 u.2)
  have hc : ContinuousAt (ncSecant Φ Y) (p (0,x)) := by
    simpa only [p,h₀',id_eq] using nc_flow_secant hY hky hδ h₀ hf x
  have ha := hc.comp (x := (0,x)) (f := p) (continuousAt_fst.prodMk hJ.fst)
  have hb := nc_flow_secant hZ hkz hδ h₀' hg x
  apply ((ha.fst.add hb.fst).prodMk ((ha.snd.clm_comp hJ.snd).add hb.snd)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.eventually_mem hI)] with u hu
  exact nc_secant_chain hY hZ h₀' u.1 u.2 (hφ _ hu) (hψ _ hu)

end RemovableSingularityLean.LocalGeometry
