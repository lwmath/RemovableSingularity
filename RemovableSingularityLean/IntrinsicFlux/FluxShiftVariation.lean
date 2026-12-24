/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcBound
public import RemovableSingularityLean.IntrinsicFlux.FluxWalkVariationBack
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftIntegral

/-!
# Variation along all available prefixes of a turn

§5. Values match at corners by equality of the
endpoint positions. For a displacement that ends inside an arc,
the variation up to that position is bounded by the full arclength
integral, in either orientation.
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

theorem flux_shift_variation {ι : Type} {L : ι → ℝ → ℝ} {g : ι → Q → E3}
    {B : Set ℝ} {f : E3 → ℝ} {w : E3 → ℝ≥0∞}
    (hb : ∀ r ∈ B, FluxArcBound L g f w r)
    {R : ℝ → E3 → E3 → Prop} (hm : FluxShiftMap R)
    (hR : R ∈ ({FluxShiftRel L g B,fun t x y => FluxShiftRel L g B t y x} :
      Set (ℝ → E3 → E3 → Prop)))
    {s : E3 → ℝ} {x y : E3} {t : ℝ} (ht : t ≤ 2*π*s x) (h : R t x y) :
    E |f y - f x| ≤ fluxShiftIntegral R s w x := by
  let H := fun u => fluxShiftPull R s (fun _ => u) w x
  have he (u) (z) (hu : R u x z) : w z ≤ H u := by
    obtain ⟨hd,hp⟩ := (hm.2.2.1 u x z).mp hu
    unfold H fluxShiftPull
    rw [indicator_of_mem hd,Function.comp_apply,hp]
  refine le_trans (b := ∫⁻ u in Ioc 0 t, H u) ?_ (lintegral_mono_set (Ioc_subset_Ioc_right ht))
  have hj (r) (i j) (hij : FluxArcNext L g r i j) :
      f (g i (r,L i r)) = f (g j (r,0)) := congrArg f hij.2.2
  rcases hR with hR|hR
  · rw [hR] at h he
    obtain ⟨ht',r,hr,p,i,j,u,v,hp,hx,hy⟩ := h
    rw [← hx,← hy]
    obtain ⟨hi,hj',hc,hl,hu,hv,heq⟩ := hp
    refine flux_walk_variation (f := fun i z => f (g i (r,z)))
      (w := fun i z => w (g i (r,z))) (hb r hr) ?_ (hj r) ht' hi hj' hc hl hu
      ⟨hv.1,hv.2.le⟩ heq
    exact fun a ha q k z hq => he a _ ⟨ha,r,hr,q,i,k,u,z,hq,hx,rfl⟩
  rw [mem_singleton_iff.mp hR] at h he
  obtain ⟨ht',r,hr,p,i,j,u,v,hp,hy,hx⟩ := h
  rw [← hx,← hy]
  refine flux_walk_variation_back (f := fun i z => f (g i (r,z)))
    (w := fun i z => w (g i (r,z))) (hb r hr) ?_ (hj r) ht' hp
  exact fun a ha q k z hq => he a _ ⟨ha,r,hr,q,k,j,z,v,hq,rfl,hx⟩

end RemovableSingularityLean.IntrinsicFlux
