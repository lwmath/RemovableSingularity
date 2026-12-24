/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxNormalIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftMap
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Recovering the normal derivative from short translations

§5. In the interior of a level arc small positive
translations stay in that arc. The measured normal on the half ball
then has the prescribed derivative at zero.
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

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}


theorem flux_normal_short {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (B : Set ℝ) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    ∃ N : E3 → E3, Measurable N ∧
      ∀ x, (0,x) ∈ fluxShiftDomain F → N x = ν x ∧
        x ∈ S ∩ closedBall (0 : E3) (1/2) ∧
        ‖fluxNormalSpeed S ν s x‖ ≤ gapBaseCurvature S x ∧
        ∃ γ : ℝ → E3, (∀ᶠ t in 𝓝[>] (0:ℝ), F t x (γ t)) ∧ γ 0 = x ∧
          HasDerivAt (N ∘ γ) (fluxNormalSpeed S ν s x) 0 := by
  classical
  intro F s
  let J := S ∩ closedBall (0 : E3) (1/2)
  let N := J.piecewise ν (fun _ => 0)
  have hc : ContinuousOn ν J := fun _ h => (hν _ h).1.mono inter_subset_left
  have hm : Measurable N := hc.measurable_piecewise continuousOn_const
    ((measurableSet_gap_surface hs).inter measurableSet_closedBall)
  refine ⟨N,hm,?_⟩
  rintro x ⟨_,_,r,hr,p,i,j,u,v,hp,rfl,_⟩
  let Y := fun z => g i (r,z)
  have hu : u ∈ Ioo 0 (L i r) := hp.2.2.2.2.1
  have hl := hu.1.trans hu.2
  have hh := flux_arc_half hs hd' hK hν hsel ha r i hl
  have hJ : Y u ∈ J := hh u (Ioo_subset_Icc_self hu)
  have he : ∀ᶠ z in 𝓝 u, Y z ∈ J :=
    (isOpen_Ioo.eventually_mem hu).mono fun z hz => hh z (Ioo_subset_Icc_self hz)
  obtain ⟨_,_,_,_,_,hd,hunit⟩ := (((ha.2 i.1).2 r).2.2.1 i.2).2.2 u hu
  obtain ⟨hn,hb⟩ := flux_arc_normal hs hd (he.mono fun _ h => h.1) (hν _ hJ)
  rw [hunit,mul_one] at hb
  have hn' : HasDerivAt (N ∘ Y) (fluxNormalSpeed S ν s (Y u)) u :=
    hn.congr_of_eventuallyEq (he.mono fun _ hz => piecewise_eq_of_mem J ν (fun _ => 0) hz)
  refine ⟨piecewise_eq_of_mem _ _ _ hJ,hJ,hb,fun t => Y (u+t),?_,by simp [Y],?_⟩
  · have ht : Tendsto (fun t : ℝ => u + t) (𝓝[>] 0) (𝓝 u) := by
      have h : ContinuousAt (fun t : ℝ => u + t) 0 :=
        continuousAt_const.add continuousAt_id
      simpa only [add_zero] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin,ht.eventually (isOpen_Ioo.eventually_mem hu)] with t ht ht'
    exact ⟨le_of_lt ht,r,hr,[i],i,i,u,u+t,
      ⟨rfl,rfl,by simp,by simpa using hl,hu,ht',by simp⟩,rfl,rfl⟩
  simpa only [Function.comp_def,one_smul] using (show
    HasDerivAt (N ∘ Y) (fluxNormalSpeed S ν s (Y u)) (u+0) by simpa using hn').scomp
      0 ((hasDerivAt_id' (0:ℝ)).const_add u)

end RemovableSingularityLean.IntrinsicFlux
