/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
import RemovableSingularityLean.IntrinsicFlux.FluxSard
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Finite transverse cuts on almost every level

§5. Apply the one-dimensional critical
value theorem to each actual terminal radius. Remove the seam,
core and vertex values before using compactness of the angular
interval. The exceptional set is common to all the selected fans.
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

private theorem flux_finite_level {u : ℝ → ℝ} {r : ℝ}
    (hc : ContinuousOn u (Icc (-π) π))
    (h : ∀ θ ∈ Icc (-π) π, u θ = r → DifferentiableAt ℝ u θ ∧ deriv u θ ≠ 0) :
    {θ ∈ Icc (-π) π | u θ = r}.Finite := by
  let I := Icc (-π) π
  let N := fun θ => {φ | u φ = r → φ = θ}
  have hn (θ) (hθ : θ ∈ I) : N θ ∈ 𝓝[I] θ := by
    by_cases he : u θ = r
    · obtain ⟨hd,hne⟩ := h θ hθ he
      have hh := hd.hasDerivAt.eventually_ne (c := u θ) hne
      filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hh)] with φ hφ hf
      exact Classical.byContradiction fun ht => hφ ht (hf.trans he.symm)
    filter_upwards [(hc θ hθ).tendsto.eventually_ne he] with φ hφ hf
    exact (hφ hf).elim
  obtain ⟨s,_,hs⟩ := (show IsCompact I from isCompact_Icc).elim_nhdsWithin_subcover N hn
  refine s.finite_toSet.subset ?_
  intro θ hθ
  obtain ⟨φ,hφ,h⟩ := mem_iUnion₂.mp (hs hθ.1)
  exact (h hθ.2).symm ▸ hφ

theorem flux_level_fans {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T) :
    let Z := fluxContributing S P V d k
    let l := fun p => k * cappedRadius S d p / 20
    let τ := fun p => fluxClosedStop (T p)
    let s := fluxRadius S P d k
    ∀ᵐ r : ℝ, (∀ p ∈ P, r ≠ 2*l p) ∧
      (∀ x ∈ fluxInterface S s ∩ V, s x = r → ¬ fluxVertex S s x) ∧
      ∀ p : Z, {θ ∈ Icc (-π) π | l p + τ p θ = r}.Finite ∧
        ∀ θ ∈ Icc (-π) π, l p + τ p θ = r →
          θ ∈ Ioo (-π) π ∧ ¬ fluxVertex S s (A p (τ p θ,θ)).1 ∧
          ContDiffAt ℝ 1 (τ p) θ ∧ deriv (τ p) θ ≠ 0 := by
  intro Z l τ s
  have hz : Z.Finite := hsel.1.subset fun _ hp => hp.1
  let _ := hz.fintype
  let u := fun p θ => l p + τ p θ
  let B := {x ∈ fluxInterface S s ∩ V | fluxVertex S s x}
  have hc : B.Countable := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,hb,_⟩,_⟩ := hsel
    exact hb
  have hv := measure_eq_zero_iff_ae_notMem.mp ((hc.image s).measure_zero volume)
  have hk' := measure_eq_zero_iff_ae_notMem.mp
    ((hsel.1.image (fun p => 2*l p)).countable.measure_zero volume)
  have hseam := measure_eq_zero_iff_ae_notMem.mp
    ((hz.image (fun p => u p π)).countable.measure_zero volume)
  have hh : ∀ᵐ r : ℝ, ∀ p : Z, ∀ θ, DifferentiableAt ℝ (u p) θ →
      u p θ = r → deriv (u p) θ ≠ 0 := ae_all_iff.mpr fun p => flux_ae_regular (u p)
  filter_upwards [hv,hk',hseam,hh] with r hr hcore hπ hreg
  have hn (x) (hx : x ∈ fluxInterface S s ∩ V) (he : s x = r) : ¬ fluxVertex S s x :=
    fun h => hr ⟨x,⟨hx,h⟩,he⟩
  refine ⟨fun p hp he => hcore ⟨p,hp,he.symm⟩,hn,?_⟩
  intro p
  obtain ⟨_,_,hc,ht⟩ := flux_turn_continuous hs hproper ho hd hk hsel p.property
  obtain ⟨_,_,_,hper,_,_,_,ha⟩ := flux_turn_lipschitz hs hproper ho hd hk hsel p.property
  have hcut (θ) (hθ : θ ∈ Icc (-π) π) (he : u p θ = r) :
      θ ∈ Ioo (-π) π ∧ ¬ fluxVertex S s (A p (τ p θ,θ)).1 ∧
      ContDiffAt ℝ 1 (τ p) θ ∧ deriv (τ p) θ ≠ 0 := by
    have hu : u p π ≠ r := fun h => hπ ⟨p,p.property,h⟩
    have hi : θ ∈ Ioo (-π) π := by
      refine ⟨lt_of_le_of_ne hθ.1 (fun h => hu ?_),lt_of_le_of_ne hθ.2 (fun h => hu ?_)⟩
      · exact (congrArg (l p + ·) hper.symm).trans (h.symm ▸ he : u p (-π) = r)
      exact h ▸ he
    have hnv := hn _ (ht θ hθ).2.2.2.1 ((ht θ hθ).2.2.1.trans he)
    have hτ := (ha θ hi hnv).1
    have hd := (hτ.differentiableAt one_ne_zero).hasDerivAt.const_add (l p)
    exact ⟨hi,hnv,hτ,hd.deriv ▸ hreg p θ hd.differentiableAt he⟩
  refine ⟨flux_finite_level (u := u p) (continuousOn_const.add hc) ?_,hcut⟩
  intro θ hθ he
  have hd := ((hcut θ hθ he).2.2.1.differentiableAt one_ne_zero).hasDerivAt.const_add (l p)
  exact ⟨hd.differentiableAt,hreg p θ hd.differentiableAt he⟩

end RemovableSingularityLean.IntrinsicFlux
