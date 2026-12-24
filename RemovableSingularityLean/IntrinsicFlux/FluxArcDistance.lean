/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenSum
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Distance to the end of a level arc

§5. The prescribed derivative has norm one in the
interior. Extend the distance inequality to both endpoints by
continuity, with no derivative assumption at a corner.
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

private theorem flux_arc_dist_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {γ : ℝ → Y} {l u v : ℝ} (hl : 0 < l)
    (hcont : Continuous γ) (hg : ∀ x ∈ Ioo 0 l, ∃ w, HasDerivAt γ w x ∧ ‖w‖ = 1)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ l) : dist (γ u) (γ v) ≤ v-u := by
  let I := Ioo 0 l
  have hlip : LipschitzOnWith 1 γ I := by
    refine (convex_Ioo _ _).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx => (hg x hx).choose_spec.1.differentiableAt) ?_
    intro x hx
    obtain ⟨w,hd,hw⟩ := hg x hx
    rw [hd.deriv]
    exact NNReal.coe_le_coe.mp hw.le
  let C := {z : Q | dist (γ z.1) (γ z.2) ≤ dist z.1 z.2}
  have hC : IsClosed C := isClosed_le
    ((hcont.comp continuous_fst).dist (hcont.comp continuous_snd)) (continuous_fst.dist continuous_snd)
  have he : closure (I ×ˢ I) ⊆ C :=
    closure_minimal (fun z hz => by
      change dist (γ z.1) (γ z.2) ≤ dist z.1 z.2
      simpa only [NNReal.coe_one,one_mul] using hlip.dist_le_mul z.1 hz.1 z.2 hz.2) hC
  have hmem : (u,v) ∈ closure (I ×ˢ I) := by
    unfold I
    rw [closure_prod_eq,closure_Ioo hl.ne]
    exact ⟨⟨hu,huv.trans hv⟩,hu.trans huv,hv⟩
  have h : dist (γ u) (γ v) ≤ dist u v := he hmem
  rwa [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr huv)] at h

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}

theorem flux_arc_distance (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (r : ℝ) (i : ↥(fluxContributing S P V d k) × ℕ) (u v : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L i r) :
    dist (g i (r,u)) (g i (r,v)) ≤ v-u := by
  rcases huv.eq_or_lt with he|hlt
  · rw [he,dist_self,sub_self]
  have hL := hu.trans_lt (hlt.trans_le hv)
  let γ := fun x => g i (r,x)
  let I := Ioo 0 (L i r)
  obtain ⟨_,hc,hd⟩ := ((ha.2 i.1).2 r).2.2.1 i.2
  have hcont : Continuous γ := (hc hL).2.2.2.2.2.1
  have hg (x) (hx : x ∈ I) : ∃ w, HasDerivAt γ w x ∧ ‖w‖ = 1 := by
    obtain ⟨_,_,_,_,_,h,hv⟩ := hd x hx
    exact ⟨_,h,hv⟩
  exact flux_arc_dist_bound hL hcont hg hu huv hv

end RemovableSingularityLean.IntrinsicFlux
