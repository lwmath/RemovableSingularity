/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTailCell
import RemovableSingularityLean.IntrinsicFlux.FluxRetainedEnergy
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surface cost of discarding short forward continuations

§5. Discard doubled cores and the terminal halves
of the minimizing rays. Sum the latter using the very same angular
trace that measures the jump mass. The estimate does not depend
on the number of centers or on the area of the surface.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_tail_surface {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {f : E3 → ℝ} (hl : LocallyLipschitzOn S f)
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let w := fun x => E (f x ^ 2 / s x ^ 2)
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    let J := fluxTraceSum Z A T (fun x => f x ^ 2 / s x)
    let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
    (∫⁻ x, (fluxEarly S P V d k A T)ᶜ.indicator w x ∂μ) ≤
      E 16 * (E svAreaFactor * J + W) := by
  intro Z s w μ J W
  let v := (fluxEarly S P V d k A T)ᶜ.indicator w
  have hm (x) (hx : x ∈ S) (hv : v x ≠ 0) : closedBall x (13/4*d) ⊆ V := by
    refine (closedBall_subset_closedBall (by linarith only [hd])).trans (hf x hx ?_)
    intro hz
    exact hv (indicator_apply_eq_zero.mpr (fun _ => by simp [w,hz]))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hsum,_⟩ := id hsel
  have henergy : (∫⁻ x, fluxEnergy S f x ∂μ) ≤ W :=
    lintegral_mono_set (show fluxOmega S P d k ⊆ S from fun _ h => h.1)
  have he := hsum (fluxEnergy S f) (flux_energy_margin hd hf)
  refine le_trans ?_ (mul_le_mul_right (add_le_add_right henergy _) _)
  unfold μ
  rw [hsum _ hm,he]
  refine (mul_le_mul_right (tsum_le_tsum (fun p : Z =>
    flux_tail_cell hs hproper ho hd hd' hk hK hsel hG hsmall hGauss p.property hl)) _).trans_eq ?_
  rw [ENNReal.tsum_mul_left,tsum_add]
  unfold J fluxTraceSum
  ring

theorem flux_retained_bound {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {f : E3 → ℝ} (hl : LocallyLipschitzOn S f)
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let w := fun x => E (f x ^ 2 / s x ^ 2)
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    let J := fluxTraceSum Z A T (fun x => f x ^ 2 / s x)
    let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
    (∫⁻ x, (fluxRetained S P V d k A T)ᶜ.indicator w x ∂μ) ≤
      E 16 * (E svAreaFactor * J + W) + E (2 * (40/(k*d))^2) * W := by
  intro Z s w μ J W
  have hm (x) (hx : x ∈ S) (hv : f x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hf x hx hv)
  have hΩ : fluxOmega S P d k ⊆ S := fun _ h => h.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := id hsel
  have he : AEMeasurable (fluxEnergy S f) μ :=
    (htest hl hm).2.2.2.2.2.2.2.1.mono_measure (Measure.restrict_mono hΩ le_rfl)
  let C := E (2 * (40/(k*d))^2)
  have he' : (∫⁻ x, fluxEnergy S f x ∂μ) ≤ W := lintegral_mono_set hΩ
  have hC : AEMeasurable (fun x => E (2 * (40/(k*d))^2) * fluxEnergy S f x) μ :=
    aemeasurable_const.mul he
  refine le_trans ?_ (add_le_add (flux_tail_surface hs hproper ho hd hd' hk hK hsel
    hG hsmall hGauss hl hf) (mul_le_mul_right he' C))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right' _ hC]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_fluxOmega hs hsel.1)] with x hx
  by_cases hn : x ∈ fluxRetained S P V d k A T
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hn)]
    exact zero_le
  rw [indicator_of_mem (mem_compl hn)]
  by_cases ha : x ∈ fluxEarly S P V d k A T
  · exact (flux_doubled_energy hsel f hx.1 (fun h => hn ⟨ha,h⟩)).trans
      (le_add_of_nonneg_left bot_le)
  rw [indicator_of_mem (mem_compl ha)]
  exact le_add_of_nonneg_right bot_le

end RemovableSingularityLean.IntrinsicFlux
