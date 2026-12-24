/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandInterior
public import RemovableSingularityLean.Weights.BandLocalOrder
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Module

/-!
# Differentiating the running integral

§6 at each nonexceptional bias, before subtracting
the common radial derivative. The first term is the actual
integral of the mean. Every boundary term has coefficient θ a_y.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem band_running_deriv (hk : Continuous k) (hi : Integrable k) (hs : Function.support k ⊆ Iic B)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    {r m : ι → X → ℝ} (hm : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < m y z)
    (hx : i ∈ s) (hr : ∀ᶠ z in 𝓝 x, r i z = 0)
    (hp : ∀ y ∈ s, y ≠ i → 0 < r y x) (hc : ∀ y ∈ s, ContinuousAt (r y) x)
    (hinj : Set.InjOn (fun y => r y x) s) (hT : ∀ y ∈ s, r y x ≠ T)
    {V D : ι → X →L[ℝ] ℝ}
    (hv : ∀ y ∈ s, HasFDerivAt (fun z => log (m y z)) (V y) x)
    (hd : ∀ y ∈ s, y ≠ i → HasFDerivAt (fun z => log (r y z)) (D y) x) :
    let A := s.filter fun y => y ≠ i ∧ r y x < T
    let P := fun y => s.filter fun a => r a x < r y x
    HasFDerivAt (fun z => bandRunning k θ s (fun y => r y z) (fun y => m y z) T)
      (-bandInterior k θ s (fun y => r y x) (fun y => m y x) T V +
        θ • ∑ y ∈ A, bandJump k θ (∑ a ∈ P y, m a x) (m y x) (r y x) • D y) x := by
  intro A P
  let M := fun y => m y x
  let F := fun y z => bandEntry k θ (∑ a ∈ P y, m a z) (m y z) (r y z) T
  let G := fun y => bandKernelTail k θ ((∑ a ∈ P y, m a x) + m y x) (r y x) T •
          bandMean (insert y (P y)) M V -
        bandKernelTail k θ (∑ a ∈ P y, m a x) (r y x) T • bandMean (P y) M V
  let J := fun y => bandJump k θ (∑ a ∈ P y, m a x) (m y x) (r y x) • D y
  have he (y) (hy : y ∈ A) : HasFDerivAt (F y) (-(G y) + θ • J y) x := by
    obtain ⟨hy',hne,hlt⟩ := mem_filter.mp hy
    have hpos := hp y hy' hne
    have htp : ∀ᶠ z in 𝓝 x, r y z ∈ Ioc 0 T :=
      (hc y hy').eventually (Ioc_mem_nhds hpos hlt)
    have hsub : P y ⊆ s := filter_subset _ _
    have hi' : i ∈ P y := mem_filter.mpr ⟨hx,hr.self_of_nhds.trans_lt hpos⟩
    have hn : y ∉ P y := fun h => (mem_filter.mp h).2.false
    have ha := band_mean_deriv hm hv (insert_subset hy' hsub) (mem_insert_of_mem hi')
    simp_rw [sum_insert hn,add_comm (m y _)] at ha
    exact band_entry_deriv hk hi hs hone hθ (σ := fun z => ∑ a ∈ P y, m a z)
      (hm.mono fun _ hz => sum_pos (fun a h => hz a (hsub h)) ⟨i,hi'⟩)
      (hm.mono fun _ hz => hz y hy') htp (band_mean_deriv hm hv hsub hi') ha (hd y hy' hne)
  have he₀ := band_fixed_deriv hi hs hone hθ (hm.mono fun _ hz => hz i hx) ht (hv i hx)
  have h := he₀.add (HasFDerivAt.fun_sum he)
  rw [sum_add_distrib,sum_neg_distrib,← smul_sum] at h
  refine HasFDerivAt.congr_of_eventuallyEq ?_
    (band_local_order hi hs hone hθ ht hm hx hr hp hc hinj hT)
  rw [band_interior hk hi hs hone hθ ht hm.self_of_nhds hx hr.self_of_nhds hp hinj hT V]
  change HasFDerivAt _ (-((1 - cumulative k (-log (m i x * T ^ θ))) • V i +
    ∑ y ∈ A, G y) + θ • ∑ y ∈ A, J y) x
  convert h using 1
  module

end RemovableSingularityLean.Weights
