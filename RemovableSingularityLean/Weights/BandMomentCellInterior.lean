/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellColumns
public import RemovableSingularityLean.Weights.BandMomentFanProfile
import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
import RemovableSingularityLean.IntrinsicFlux.FluxSurfacePull
import RemovableSingularityLean.IntrinsicFlux.FluxRayBranch
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Interior labels and differentiability of the stopping time

§7. Discard the terminal graph, the angular seam and the
preimage of the null set of vertex angles.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius

variable {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem band_moment_cell_interior (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp' : p ∈ fluxContributing S P V d k) :
    let l := k * R S d p / 20
    let τ := fluxClosedStop (T p)
    let X := fun z => (A p z).1
    let s := fluxRadius S P d k
    0 < l ∧ EqOn τ (T p) Θ ∧ ∀ᵐ q ∂volume.restrict (fluxParams S P d k p (A p)),
      q.2 ∈ Ioo (-π) π ∧ q.1 ∈ Ioo l (T p q.2) ∧ q.1 < 2*d ∧
      DifferentiableAt ℝ τ q.2 ∧ s (X q) = l + q.1 ∧
      fluxDirection S s (X q) = (A p q).2 ∧
      fluxCoreWeight S P d k (X q) = fluxRadiusCut (q.1/l) := by
  intro l τ X s
  let J := fluxParams S P d k p (A p)
  obtain ⟨_,_,he,_,_,_,hv,hreg⟩ := flux_turn_lipschitz hs hp ho hd hk hsel hp'
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp'.1).1)) (by norm_num)
  refine ⟨hl,he,?_⟩
  have hθ : ∀ᵐ θ : ℝ, θ ∈ Θ → θ ∈ Ioo (-π) π ∧ DifferentiableAt ℝ τ θ := by
    filter_upwards [volume.ae_ne π,hv] with θ hθ hv'
    intro hi
    have hu : θ ∈ Ioo (-π) π := ⟨hi.1,lt_of_le_of_ne hi.2 hθ⟩
    exact ⟨hu,(hreg θ hu (hv' hi)).1.differentiableAt (by decide)⟩
  have hq : ∀ᵐ z : Q, z.2 ∈ Θ → z.2 ∈ Ioo (-π) π ∧ DifferentiableAt ℝ τ z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae hθ
  have hfan := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨_,_,δ,hδ,_,_,_,hA,h0,_⟩,_,_,_,hstop⟩ := hfan p hp'
  have hi : IsSigmaCompact J := flux_params_sigma hs hp'.1 hk hδ hA
    (fun θ => congrArg Prod.fst (h0 θ))
  have hm : MeasurableSet (massBeforeCut J) := by
    obtain ⟨B,hB,he'⟩ := (mass_before_cut hi).1
    exact he' ▸ MeasurableSet.iUnion fun n => (hB n).measurableSet
  have hc : J =ᵐ[volume] massBeforeCut J := by
    refine ae_eq_set.mpr ⟨(mass_before_cut hi).2,?_⟩
    rw [sdiff_eq_empty.mpr (show massBeforeCut J ⊆ J from fun _ h => h.1),measure_empty]
  have hcut : ∀ᵐ q ∂volume.restrict J, q ∈ massBeforeCut J := by
    rw [Measure.restrict_congr_set hc]
    exact ae_restrict_mem hm
  filter_upwards [hcut,ae_restrict_of_ae hq] with q hm' hθ'
  have hi' : q.2 ∈ Θ := hm'.1.1.2
  obtain ⟨hT,ht,_,hin,_⟩ := hstop q.2 hi'
  have hq' : q.1 ∈ Ioo l (T p q.2) := by
    rw [← (flux_params_slice hi' hT.2 hl ht).2]
    exact hm'
  have hu : q.1 ∈ Ioo 0 (T p q.2) := ⟨hl.trans hq'.1,hq'.2⟩
  have hd' : q.1 < 2*d := hm'.1.1.1.2
  have hx := (flux_ray_branch hs hd hk hsel hp' hi' hu).1
  exact ⟨(hθ' hi').1,hq',hd',(hθ' hi').2,hm'.1.2,flux_direction_eq (hin q.1 hu).2,
    band_moment_fan_core (θ := q.2) hs hd hk hsel hp' ⟨hu.1.le,hd'⟩ hx hm'.1.2⟩

end RemovableSingularityLean.Weights
