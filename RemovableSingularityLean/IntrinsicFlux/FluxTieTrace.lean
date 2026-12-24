/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTieSpeed
public import RemovableSingularityLean.IntrinsicFlux.FluxTieValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The signed trace as an angular density

§5. Each regular endpoint is in the working portion.
The angular seam is null. At the other nonvertex angles the actual
terminal derivative determines the value for the incoming direction.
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

theorem flux_terminal_half {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) :
    (A p (T p θ,θ)).1 ∈ S ∩ closedBall (0 : E3) (1/2) := by
  have hsel' := hsel
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel'
  obtain ⟨_,_,δ,hδ,_,_,_,hA,h0,_⟩ := (hfan p hp).1
  have ht := ((flux_turn_continuous hs hproper ho hd hk hsel hp).2.2.2 θ
    (Ioc_subset_Icc_self hθ)).2.1
  rw [(flux_turn_lipschitz hs hproper ho hd hk hsel hp).2.2.1 hθ] at ht
  exact (flux_fan_normal (q := (T p θ,θ)) hs hν hδ hd'
    (mem_ball_zero_iff.mp (hK (hPK hp.1).2)) hA (fun φ => congrArg Prod.fst (h0 φ)) ht).1

theorem flux_tie_trace {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {B : Data → Cov} {f : E3 → ℝ} {u : E3 → E3 → ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    let τ := fluxClosedStop (T p)
    let X := fun z => (A p z).1
    let s := fluxRadius S P d k
    (∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      D X q (1,0) = (A p q).2 ∧
      D X q (0,1) = (ε * fluxPolarDensity (A p) q) • tubeCross (ν (X q)) (A p q).2) →
    (∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ¬ fluxVertex S s x →
      ∀ b ∈ fluxIncoming S s x, ∀ c ∈ fluxIncoming S s x, b ≠ c →
        ∃ g : E3 → ℝ, defines_surface_at 2 g S x ∧ ν =ᶠ[𝓝[S] x] gapLocalNormal g ∧
          u x b = f x ^ 2 * fluxTieForm B g x b c) →
    ∀ᵐ θ ∂volume.restrict (Ioc (-π) π),
      ε * fluxBoundaryValue (A p) ν B f τ θ =
        u (A p (T p θ,θ)).1 (A p (T p θ,θ)).2 * fluxPolarDensity (A p) (T p θ,θ) := by
  intro τ X s hor hu
  let y := fun θ => X (τ θ,θ)
  obtain ⟨hA,_,_,ht⟩ := flux_turn_continuous hs hproper ho hd hk hsel hp
  obtain ⟨_,_,he,_,_,_,hn,hreg⟩ := flux_turn_lipschitz hs hproper ho hd hk hsel hp
  have heq : Ioo (-π) π =ᵐ[volume] Ioc (-π) π := Ioo_ae_eq_Ioc
  rw [← Measure.restrict_congr_set heq]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hn] with θ hθ h
  have hθ' := Ioo_subset_Ioc_self hθ
  have hnv := h hθ'
  obtain ⟨hτ,_,_,_,_,hb,c,hc,hne,_⟩ := hreg θ hθ hnv
  have hx := flux_terminal_half hs hproper ho hd hd' hk hK hsel hp hν hθ'
  rw [← he hθ'] at hx ⊢
  obtain ⟨g,hg,hνg,hval⟩ := hu _ hx hnv _ hb _ hc hne
  have hi := (ht θ (Ioo_subset_Icc_self hθ)).2.1
  have hS : ∀ᶠ φ in 𝓝 θ, y φ ∈ S :=
    Filter.Eventually.mono (Icc_mem_nhds hθ.1 hθ.2) fun φ hφ => (ht φ hφ).2.2.2.1.1.1
  obtain ⟨hr,ha⟩ := hor (τ θ,θ) hi
  rw [hval]
  exact flux_tie_value B f hs hε (hτ.differentiableAt one_ne_zero)
    ((hA _ hi θ).2.fst.differentiableAt one_ne_zero) hS hg hνg hb hc hne hr ha
    (flux_tie_speed hs hproper ho hd hk hsel hp θ hθ hnv c hc)


end RemovableSingularityLean.IntrinsicFlux
