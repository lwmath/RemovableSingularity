/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcBound
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftHit
import RemovableSingularityLean.IntrinsicFlux.FluxWalkVariation

/-!
# Comparing a starting value with the value at a crossing

§5. Stop the walk at the right endpoint of its last
arc. The variation up to that endpoint is bounded by the gradient
integral for the whole turn, since a hit occurs before the turn ends.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry OneSidedCurvature
open scoped Real ENNReal

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

theorem flux_hit_variation {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} {ε : ↥(fluxContributing S P V d k) → ℝ}
    {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    {f : E3 → ℝ} (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r)
    {r : ℝ} (hr : r ∈ B) {p : List (↥(fluxContributing S P V d k) × ℕ)}
    {i j : ↥(fluxContributing S P V d k) × ℕ} {x : ℝ}
    (hp : FluxShiftHit (fun j => L j r) (FluxArcNext L g r) (2*π*r) p i j x) :
    E |f (g i (r,x))| ≤ E |f (g j (r,L j r))| +
      fluxShiftIntegral (FluxShiftRel L g B) (fluxRadius S P d k)
        (fun u => E ‖gapBaseGradient S f u‖) (g i (r,x)) := by
  let X := g i (r,x)
  let Y := g j (r,L j r)
  let s := fluxRadius S P d k
  let w := fun u => E ‖gapBaseGradient S f u‖
  let t := (p.map fun m => L m r).sum - x
  let W := fun u => fluxShiftPull (FluxShiftRel L g B) s (fun _ => u) w X
  obtain ⟨hi,hj,hc,hl,hx,ht⟩ := hp
  have hrad : s X = r := ((((ha.2 i.1).2 r).2.2.1 i.2).2.2 x hx).2.2.2.1
  have htime : t ≤ 2*π*s X := by rw [hrad]; exact ht.2.le
  have htr : |f X| ≤ |f Y| + |f Y - f X| := by
    simpa only [zero_sub,abs_neg] using abs_sub_le 0 (f Y) (f X)
  refine ((ENNReal.ofReal_le_ofReal htr).trans ENNReal.ofReal_add_le).trans (add_le_add le_rfl ?_)
  refine le_trans (b := ∫⁻ u in Ioc 0 t, W u) ?_ (lintegral_mono_set (Ioc_subset_Ioc_right htime))
  have hm := (flux_shift_maps hsel ha hb.1).1
  have hjoin (m n) (h : FluxArcNext L g r m n) :
      f (g m (r,L m r)) = f (g n (r,0)) := congrArg f h.2.2
  refine flux_walk_variation (f := fun m z => f (g m (r,z))) (w := fun m z => w (g m (r,z)))
    (hbound r hr) ?_ hjoin ht.1.le hi hj hc hl hx
    ⟨hl j (List.mem_of_getLast? hj),le_rfl⟩ ?_
  · intro u hu q m z hq
    have hrel : FluxShiftRel L g B u X (g m (r,z)) := ⟨hu,r,hr,q,i,m,x,z,hq,rfl,rfl⟩
    obtain ⟨hd,he⟩ := (hm.2.2.1 _ _ _).mp hrel
    unfold W fluxShiftPull
    rw [indicator_of_mem hd,Function.comp_apply,he]
  rw [sub_add_cancel,add_sub_cancel]

end RemovableSingularityLean.IntrinsicFlux
