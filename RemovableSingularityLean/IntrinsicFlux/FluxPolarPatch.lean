/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarColumns
public import RemovableSingularityLean.IntrinsicFlux.FluxPolarFormRegular

/-!
# A polar disk with a fixed orientation

§5. The nonzero angular coefficient has constant
sign on a small disk. Only its absolute value is the area density.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "D" => fderiv ℝ

local notation "Q" => ℝ × ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Translation of the parameter centre in the two Euclidean coordinates. -/
@[expose] noncomputable def fluxPolarShift (q : Q) (u : Plane) : Q := (q.1 + u 0,q.2 + u 1)

theorem flux_polar_patch {A : Q → E3 × E3} {G : E3 → Q} {g : E3 → ℝ}
    {B : Data → Cov} {q : Q} {S : Set E3} {I : Set ℝ} {j : Q → ℝ}
    (hs : embedded_surface S) (hA : MassFlowOn S A I) (ho : IsOpen I) (ht : q.1 ∈ I)
    (hG : ContDiffAt ℝ 1 G (A q).1) (hi : ∀ᶠ p in 𝓝 q, G (A p).1 = p)
    (hg : defines_surface_at 2 g S (A q).1) (hB : ContDiff ℝ ∞ B)
    (hj : ∀ p : Q, p.1 ∈ I →
      let L := D (fun y => (A y).1) p
      0 < j p ∧ ⟪L (1,0),L (0,1)⟫ = 0 ∧ ⟪L (0,1),L (0,1)⟫ = j p ^ 2) :
    let X := fluxPolarParam A q
    let N := gapLocalNormal g
    let E := fluxPolarFrame A G g
    ∃ ε R : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < R ∧ ∀ u ∈ ball (0 : Plane) R,
      let p := fluxPolarShift q u
      p.1 ∈ I ∧ G (X u) = p ∧ defines_surface_at 2 g S (X u) ∧
      ContDiffAt ℝ 1 X u ∧ ContDiffAt ℝ 1 (fluxMovingCovector B N E) (X u) ∧
      ContDiffAt ℝ 1 N (X u) ∧ D X u (b 0) = E 0 (X u) ∧
      D X u (b 1) = (ε * j p) • E 1 (X u) := by
  intro X N E
  let J := fluxSignedJac A G g
  let P := fluxPolarShift q
  have hc : ContDiffAt ℝ 1 A q := (hA _ ht q.2).2
  have hJ : ContinuousAt J q := (flux_polar_form_regular hc hG hi.self_of_nhds hg hB).2
  have hP : Tendsto P (𝓝 0) (𝓝 q) := by
    have hc' : Continuous P := (continuous_const.add (PiLp.continuous_apply 2 _ 0)).prodMk
      (continuous_const.add (PiLp.continuous_apply 2 _ 1))
    simpa [P,fluxPolarShift] using hc'.tendsto (0 : Plane)
  have he : ∀ᶠ u in 𝓝 (0 : Plane),
      let p := P u
      p.1 ∈ I ∧ G (X u) = p ∧ defines_surface_at 2 g S (X u) ∧
      ContDiffAt ℝ 1 X u ∧ ContDiffAt ℝ 1 (fluxMovingCovector B N E) (X u) ∧
      ContDiffAt ℝ 1 N (X u) ∧ D X u (b 0) = E 0 (X u) ∧
      D X u (b 1) = J p • E 1 (X u) ∧ |J p| = j p := by
    have hX : Tendsto X (𝓝 0) (𝓝 (A q).1) := hc.fst.continuousAt.tendsto.comp hP
    filter_upwards [hP.eventually (continuousAt_fst.eventually (ho.eventually_mem ht)),hP.eventually hi,
      hX.eventually (gap_local_normal_eventually hg),hX.eventually (hG.eventually (by simp))]
      with u hu hi' hn hd
    obtain ⟨hpos,h₁,h₂⟩ := hj (P u) hu
    obtain ⟨hx,h₀,h₁',hab⟩ := flux_polar_columns hs hA ho q u hpos hu hi' hn.2.2.1 h₁ h₂
    have hh := (flux_polar_form_regular (p := P u) (hA _ hu (P u).2).2 hd hi' hn.2.2.1 hB).1
    exact ⟨hu,hi',hn.2.2.1,hx,hh,hn.1,h₀,h₁',hab⟩
  have h₀ : P 0 = q := by simp [P,fluxPolarShift]
  have hne : J q ≠ 0 := by
    have h := he.self_of_nhds.2.2.2.2.2.2.2.2
    rw [h₀] at h
    exact abs_pos.mp (h.symm ▸ (hj q ht).1 : 0 < |J q|)
  obtain ⟨ε,hε,hsgn⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ᶠ u in 𝓝 (0 : Plane), J (P u) = ε * |J (P u)| := by
    rcases lt_or_gt_of_ne hne with hn|hp
    · refine ⟨-1,Or.inr rfl,?_⟩
      filter_upwards [hP.eventually (hJ.eventually (gt_mem_nhds hn))] with u hu
      simp [abs_of_neg (show J (P u) < 0 from hu)]
    · refine ⟨1,Or.inl rfl,?_⟩
      filter_upwards [hP.eventually (hJ.eventually (lt_mem_nhds hp))] with u hu
      simp [abs_of_pos (show 0 < J (P u) from hu)]
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp (he.and hsgn)
  refine ⟨ε,R,hε,hR,fun u hu => ?_⟩
  obtain ⟨⟨ht',hi',hg',hx,hh,hn,h₁,h₂,ha⟩,hsign⟩ := hr hu
  rw [hsign,ha] at h₂
  exact ⟨ht',hi',hg',hx,hh,hn,h₁,h₂⟩


end RemovableSingularityLean.IntrinsicFlux
