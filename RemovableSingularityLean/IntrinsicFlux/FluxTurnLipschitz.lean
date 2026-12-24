/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnContinuous
import RemovableSingularityLean.IntrinsicFlux.FluxStopSpeed
import RemovableSingularityLean.IntrinsicFlux.FluxStopBound
import RemovableSingularityLean.IntrinsicFlux.FluxStopLipschitz
import RemovableSingularityLean.IntrinsicFlux.FluxEndpointLipschitz
import RemovableSingularityLean.IntrinsicFlux.FluxActive
import RemovableSingularityLean.IntrinsicFlux.FluxInterfaceCenter

/-!
# Lipschitz polar domains for the selected cells

§5. Each terminal curve closes at the
angular seam. The time and position are Lipschitz on the closed
angle interval. At every regular interior angle the speed satisfies
the half-jump identity for the actual endpoint. No bound independent
of the cell is claimed for its Lipschitz constant.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

local notation "Q" => ℝ × ℝ
local notation "R" => cappedRadius
local notation "D" => intrinsicEDist

theorem flux_turn_lipschitz {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k) :
    let τ := fluxClosedStop (T p)
    let y := fun θ => (A p (τ θ,θ)).1
    let e := fun θ => (A p (τ θ,θ)).2
    let s := fluxRadius S P d k
    (∃ L, LipschitzOnWith L τ (Icc (-π) π)) ∧ (∃ M, LipschitzOnWith M y (Icc (-π) π)) ∧
    EqOn τ (T p) (Ioc (-π) π) ∧ τ (-π) = τ π ∧ y (-π) = y π ∧ e (-π) = e π ∧
    (∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ¬ fluxVertex S s (y θ)) ∧
    ∀ θ ∈ Ioo (-π) π, ¬ fluxVertex S s (y θ) →
      ContDiffAt ℝ 1 τ θ ∧ ContDiffAt ℝ 1 y θ ∧ deriv y θ ≠ 0 ∧
      ⟪e θ,deriv y θ⟫ = deriv τ θ ∧ ‖deriv τ θ‖ ≤ ‖deriv y θ‖ ∧
      e θ ∈ fluxIncoming S s (y θ) ∧ ∃ v ∈ fluxIncoming S s (y θ), e θ ≠ v ∧
        ‖e θ - v‖ / 2 * ‖deriv y θ‖ = fluxPolarDensity (A p) (τ θ,θ) := by
  intro τ y e s
  obtain ⟨hA,hper,hc,ht⟩ := flux_turn_continuous hs hproper ho hd hk hsel hp
  obtain ⟨_,hPK,_,hsep,_,_,_,_,hmin,_,_,_,_,⟨G,hG,_⟩,⟨_,hinc,_,hnull,_⟩,_⟩ := hsel
  have hPS : P ⊆ S := hPK.trans inter_subset_left
  have he : EqOn τ (T p) (Ioc (-π) π) := fun _ h => ite_eq_right h.1.ne'
  have hy (θ) (hθ : θ ∈ Icc (-π) π) := (ht θ hθ).2.2.2.1
  have hC (θ) (hθ : θ ∈ Icc (-π) π) := hmin (y θ) ⟨(hy θ hθ).1.1,(hy θ hθ).2⟩
    (flux_interface_not_center hs hPS hd hk hsep (hy θ hθ).1)
  have he' (θ) (hθ : θ ∈ Ioc (-π) π) : e θ ∈ fluxIncoming S s (y θ) := by
    dsimp only [e,y]
    rw [he hθ]
    exact hinc (p,θ) ⟨hp,hθ⟩
  have hreg (θ) (hθ : θ ∈ Ioo (-π) π) (hn : ¬ fluxVertex S s (y θ)) :
      ContDiffAt ℝ 1 τ θ ∧ ContDiffAt ℝ 1 y θ ∧ deriv y θ ≠ 0 ∧
      ⟪e θ,deriv y θ⟫ = deriv τ θ ∧ ‖deriv τ θ‖ ≤ ‖deriv y θ‖ ∧
      e θ ∈ fluxIncoming S s (y θ) ∧ ∃ v ∈ fluxIncoming S s (y θ), e θ ≠ v ∧
        ‖e θ - v‖ / 2 * ‖deriv y θ‖ = fluxPolarDensity (A p) (τ θ,θ) := by
    have hθ' := Ioo_subset_Icc_self hθ
    have hθ'' := Ioo_subset_Ioc_self hθ
    have hm := mem_of_superset (isOpen_Ioo.mem_nhds hθ) Ioo_subset_Icc_self
    have hchart : FluxAngleChart S s (A p) (τ θ,θ) (G (p,θ)) := by
      rw [he hθ'']
      exact hG (p,θ) ⟨hp,hθ''⟩
    obtain ⟨C,hfin,_,hu,ha,hprof⟩ := hC θ hθ'
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
      flux_stop_speed (C := C) (l := k * R S d p / 20) (T := τ) hs hd hk hPS hA
        (ht θ hθ').2.1 ((hc θ hθ').continuousAt hm) hchart
        (Filter.Eventually.mono hm fun φ hφ => ⟨(hy φ hφ).1,(ht φ hφ).2.2.1⟩)
        hn hfin hu ha hprof
    exact ⟨h₁,h₂,h₃,h₄,h₅,he' θ hθ'',h₆⟩
  have hL : ∃ L, LipschitzOnWith L τ (Icc (-π) π) := by
    apply flux_stop_lipschitz hc
    intro θ hθ
    obtain ⟨C,hfin,_,hu,ha,hprof⟩ := hC θ hθ
    refine flux_stop_bound (s := s) (T := τ) hs hA (ht θ hθ).2.1 (hc θ hθ)
      (hy θ hθ).1.1 (fun φ hφ => (hy φ hφ).1.1) (ht θ hθ).2.2.2.2 hfin hu hprof
      (flux_active hs hd hk hPS hfin ha hprof) ?_
    intro φ hφ hn
    obtain ⟨hd,_,_,_,hrest⟩ := hreg φ hφ hn
    exact ⟨hd.differentiableAt one_ne_zero,hrest⟩
  have hπ : π ∈ Ioc (-π) π := ⟨(neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos,le_rfl⟩
  have heπ : τ (-π) = τ π := (ite_eq_left rfl).trans (he hπ).symm
  have hseam : A p (τ (-π),-π) = A p (τ π,π) := by
    rw [heπ]
    have h := hper _ (ht π (Ioc_subset_Icc_self hπ)).2.1 (-π)
    simpa only [two_mul,neg_add_cancel_left] using h.symm
  refine ⟨hL,flux_endpoint_lipschitz hA (fun θ hθ => (ht θ hθ).2.1) hL.choose_spec,
    he,heπ,congrArg Prod.fst hseam,congrArg Prod.snd hseam,?_,hreg⟩
  filter_upwards [hnull] with θ hθ hi
  have hv : y θ ∈ V := (hy θ (Ioc_subset_Icc_self hi)).2
  dsimp only [y] at hv ⊢
  rw [he hi] at hv ⊢
  exact hθ hi p hp hv

end RemovableSingularityLean.IntrinsicFlux
