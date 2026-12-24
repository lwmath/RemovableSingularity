/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxStokesCell
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Separating the terminal and core traces

§5. The core trace is continuous because the radius is
constant. Adding it to the integrable difference from Stokes gives
integrability of the terminal trace on the closed angular interval.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory Metric RemovalCriteria LocalGeometry OneSidedCurvature
open scoped Real ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)

/-- The weighted covector evaluated along the trace of the normal at a prescribed radius. -/
@[expose] noncomputable def fluxBoundaryValue (A : Q → E3 × E3) (ν : E3 → E3)
    (B : Data → Cov) (f : E3 → ℝ) (τ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  let X := fun z => (A z).1
  let N := ν ∘ X
  let e := fun z => fluxOrientedFrame (N z) (A z).2
  let W := fun z => f (X z) ^ 2 • B ((X z,N z),e z)
  W (τ θ,θ) (deriv (fun φ => N (τ φ,φ)) θ)

theorem flux_boundary_split {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f) {B : Data → Cov} (hB : ContDiff ℝ ∞ B) :
    let l := k * cappedRadius S d p / 20
    let g := fluxBoundaryValue (A p) ν B f
    IntervalIntegrable (g (fluxClosedStop (T p))) volume (-π) π ∧
    IntervalIntegrable (g (fun _ => l)) volume (-π) π ∧
    ∀ θ, fluxTurnBoundary (A p) ν B f l (T p) θ =
      g (fluxClosedStop (T p)) θ - g (fun _ => l) θ := by
  intro l g
  obtain ⟨⟨b,hb,_,hreg,_,hW,_⟩,_,hG,_⟩ :=
    flux_turn_stokes hs hproper ho hd hd' hk hK hsel hp hν hf hB
  let z := fun θ : ℝ => (l,θ)
  let N := fun q => ν (A p q).1
  have hm : MapsTo z (Icc (-π) π) (Icc l b ×ˢ Icc (-π) π) :=
    fun _ h => ⟨left_mem_Icc.mpr hb.1.le,h⟩
  have hc : ContinuousOn (deriv (N ∘ z)) (Icc (-π) π) := by
    intro θ hθ
    have hz : ContDiffAt ℝ 1 z θ := contDiffAt_const.prodMk contDiffAt_id
    have hn : ContDiffAt ℝ 1 (N ∘ z) θ := (hreg _ (hm hθ)).2.comp θ hz
    exact ((hn.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have hi : IntervalIntegrable (g (fun _ => l)) volume (-π) π :=
    ContinuousOn.intervalIntegrable_of_Icc (neg_le_self Real.pi_pos.le)
      ((hW.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hm).clm_apply hc)
  refine ⟨?_,hi,fun _ => rfl⟩
  have he : g (fluxClosedStop (T p)) =
      fluxTurnBoundary (A p) ν B f l (T p) + g (fun _ => l) := by
    funext θ
    exact (sub_add_cancel _ _).symm
  rw [he]
  exact hG.add hi

end RemovableSingularityLean.IntrinsicFlux
