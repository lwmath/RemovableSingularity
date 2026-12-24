/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTieTrace
public import RemovableSingularityLean.IntrinsicFlux.FluxLabelParts
public import RemovableSingularityLean.IntrinsicFlux.FluxSignedParts
import Mathlib.Tactic.Positivity

/-!
# Cancellation of the signed terminal traces

§5. Compare the traces in opposite orientations
on the same regular interface. The mixed jump term uses the
angular derivative bound and the same terminal weights as the
trace estimate, even for two arrivals from one center.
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

theorem flux_terminal_jump {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f) {B : Data → Cov} (hB : ContDiff ℝ ∞ B)
    {M : ℝ} (hm : 0 < M) (hM : ∀ p ∈ fluxFrames, ‖fluxAngularD B p‖ ≤ 2*M)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let Z := fluxContributing S P V d k
    ∀ ε : Z → ℝ, (∀ p, ε p = 1 ∨ ε p = -1) →
    (∀ p : Z, ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      let X := fun z => (A p z).1
      D X q (1,0) = (A p q).2 ∧
      D X q (0,1) = (ε p * fluxPolarDensity (A p) q) • tubeCross (ν (X q)) (A p q).2) →
    let b := fun p : Z => fluxBoundaryValue (A p) ν B f (fluxClosedStop (T p))
    E |∑' p : Z, ε p * ∫ θ in -π..π, b p θ| ≤
      E (2*(π*M)) * fluxTraceSum Z A T (fun x => f x ^ 2 * gapBaseCurvature S x) := by
  intro Z ε hε hor b
  let s := fluxRadius S P d k
  let Y := fluxEndpoint A T
  obtain ⟨u,hz,hu⟩ := flux_tie_representative hs hν hB hm hM s f
  let w := fun q => u (Y q).1 (Y q).2
  let g := fun p θ => ε p * b p θ
  have hg (p : Z) : IntervalIntegrable (g p) volume (-π) π :=
    (flux_boundary_split hs hproper ho hd hd' hk hK hsel p.property hν hf hB).1.const_mul _
  have he (p : Z) : ∀ᵐ θ ∂volume.restrict (Ioc (-π) π),
      g p θ = w (p,θ) * fluxPolarDensity (A p) (T p θ,θ) :=
    flux_tie_trace (B := B) (f := f) (u := u) hs hproper ho hd hd' hk hK hsel p.property
      hν (hε p) (hor p) (fun x hx hn a ha c hc hne => (hu x hx hn a ha c hc hne).2)
  have hZ : Z.Finite := hsel.1.subset fun _ h => h.1
  have hi : (∑' p : Z, ε p * ∫ θ in -π..π, b p θ) = ∑' p : Z, ∫ θ in -π..π, g p θ :=
    tsum_congr fun p => (intervalIntegral.integral_const_mul _ _).symm
  rw [hi]
  refine flux_signed_parts hZ hg (flux_label_parts hs hd hk hsel hf hbuf
    (C := 2*(π*M)) (by positivity) w g hg he (fun q _ h => hz _ _ h) ?_)
  intro q hq r hr hne heq hn _
  have hx : (Y q).1 ∈ S ∩ closedBall (0 : E3) (1/2) :=
    flux_terminal_half hs hproper ho hd hd' hk hK hsel hq.1 hν hq.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨hinj,hinc,_⟩,_⟩ := hsel
  have hne' : (Y q).2 ≠ (Y r).2 := fun h => hne (hinj hq hr (Prod.ext heq h))
  have hr' : (Y r).2 ∈ fluxIncoming S s (Y q).1 := by
    change (Y q).1 = (Y r).1 at heq
    rw [heq]
    exact hinc _ hr
  change (Y q).1 = (Y r).1 at heq
  unfold w
  rw [← heq]
  exact (hu _ hx hn _ (hinc q hq) _ hr' hne').1


end RemovableSingularityLean.IntrinsicFlux
