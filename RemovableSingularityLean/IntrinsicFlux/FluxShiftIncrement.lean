/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxWalkIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftMap

/-!
# The normal increment through all intermediate corners

§5. The integral is in physical arclength. The
normal is evaluated at the actual endpoints. A corner is used as
a junction of the primitives and is omitted only in the integral.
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

/-- Translated vector field on the available time-position pairs. -/
@[expose] noncomputable def fluxShiftVector (R : ℝ → E3 → E3 → Prop)
    (w : E3 → E3) (x : E3) (t : ℝ) : E3 :=
  (fluxShiftDomain R).indicator (w ∘ fluxShiftPoint R) (t,x)

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}


theorem flux_shift_increment {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftLevels L g B)
    {t : ℝ} {x y : E3} (h : FluxShiftRel L g B t x y) :
    let F := FluxShiftRel L g B
    let w := fluxNormalSpeed S ν (fluxRadius S P d k)
    IntegrableOn (fluxShiftVector F w x) (Ioc 0 t) ∧
      (∫ z in Ioc 0 t, fluxShiftVector F w x z) = ν y - ν x := by
  intro F w
  have hm := (flux_shift_maps hsel ha hb).1
  obtain ⟨ht,r,hr,p,i,j,u,v,hp,rfl,rfl⟩ := h
  obtain ⟨hi,hj,hc,hl,hu,hv,he⟩ := hp
  refine flux_walk_integral (f := fun i z => ν (g i (r,z))) (w := fun i z => w (g i (r,z)))
    (flux_normal_integral hs hd' hK hν hsel ha r) ?_
    (fun _ _ h => congrArg ν h.2.2) ht hi hj hc hl hu ⟨hv.1,hv.2.le⟩ he
  intro a ha q k z hq
  have hn : F a (g i (r,u)) (g k (r,z)) := ⟨ha,r,hr,q,i,k,u,z,hq,rfl,rfl⟩
  obtain ⟨hd,hx⟩ := (hm.2.2.1 _ _ _).mp hn
  unfold fluxShiftVector
  rw [indicator_of_mem hd,Function.comp_apply,hx]

end RemovableSingularityLean.IntrinsicFlux
