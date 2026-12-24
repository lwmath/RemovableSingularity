/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftUnique
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalkEquality

/-!
# Surface area under translation by a level-dependent length

§5. The two functions agree along the graph of the
translation and vanish off its domain and range respectively. The
same decomposition works for both weights.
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

theorem flux_shift_area (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (hP : P.Finite) {B : Set ℝ} (hb : FluxShiftLevels L g B)
    {t : ℝ → ℝ} (ht : ∀ r, 0 ≤ r → 0 ≤ t r)
    {f w : E3 → ℝ≥0∞}
    (hbf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (hbw : ∀ x ∈ S, w x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (hf : AEMeasurable f ((surfaceMeasure E3).restrict (fluxOmega S P d k)))
    (hw : AEMeasurable w ((surfaceMeasure E3).restrict (fluxOmega S P d k))) :
    let s := fluxRadius S P d k
    let F := fun x => FluxShiftRel L g B (t (s x)) x
    (∀ x ∈ fluxOmega S P d k, f x ≠ 0 → ∃ y, F x y) →
    (∀ x y, F x y → f x = w y) →
    (∀ y ∈ fluxOmega S P d k, w y ≠ 0 → ∃ x, F x y) →
    (∫⁻ x in fluxOmega S P d k, f x ∂surfaceMeasure E3) =
      ∫⁻ y in fluxOmega S P d k, w y ∂surfaceMeasure E3 := by
  intro s F hcov he hcov'
  let Z := fluxContributing S P V d k
  have hZ : Z.Finite := hP.subset fun _ h => h.1
  let _ := hZ.fintype
  rw [flux_open_sum ha hbf hf,flux_open_sum ha hbw hw]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hb.2.1] with r hr
  have hmem (i : ↥Z × ℕ) (u) (hu : u ∈ Ioo 0 (L i r)) :
      g i (r,u) ∈ fluxOmega S P d k ∧ s (g i (r,u)) = r := by
    obtain ⟨_,_,hx,hx',_⟩ := (((ha.2 i.1).2 r).2.2.1 i.2).2.2 u hu
    exact ⟨hx,hx'⟩
  refine flux_shift_walk_integral_eq (L := fun i => L i r)
    (hb.2.2 r hr).2.1 (hb.2.2 r hr).2.2 (t r)
    (fun i u => f (g i (r,u))) (fun j v => w (g j (r,v))) ?_ ?_ ?_
  · intro i
    refine Eventually.of_forall fun u hu h => ?_
    obtain ⟨y,hy⟩ := hcov _ (hmem i u hu).1 h
    change FluxShiftRel L g B (t (s (g i (r,u)))) (g i (r,u)) y at hy
    rw [(hmem i u hu).2] at hy
    obtain ⟨_,r',_,p,i',j,u',v,hp,hx,_⟩ := hy
    obtain ⟨rfl,hq⟩ := flux_open_injective (u := (r,u)) (v := (r',u')) ha hu hp.2.2.2.2.1 hx.symm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
    exact ⟨p,j,v,hp⟩
  · intro p i j u v hp
    have hr' := (hmem i u hp.2.2.2.2.1).2
    have hpos : 0 ≤ r := (show 0 ≤ s (g i (r,u)) from ENNReal.toReal_nonneg).trans_eq hr'
    apply he
    unfold F
    rw [hr']
    exact ⟨ht r hpos,r,hr,p,i,j,u,v,hp,rfl,rfl⟩
  intro j
  refine Eventually.of_forall fun v hv h => ?_
  obtain ⟨x,hx⟩ := hcov' _ (hmem j v hv).1 h
  have hxy : s x = r := (flux_shift_points ha hx).2.2.2.1.trans (hmem j v hv).2
  change FluxShiftRel L g B (t (s x)) x (g j (r,v)) at hx
  rw [hxy] at hx
  obtain ⟨_,r',_,p,i,j',u,v',hp,_,hy⟩ := hx
  obtain ⟨rfl,hq⟩ := flux_open_injective (u := (r,v)) (v := (r',v')) ha hv hp.2.2.2.2.2.1 hy.symm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
  exact ⟨p,i,u,hp⟩

end RemovableSingularityLean.IntrinsicFlux
