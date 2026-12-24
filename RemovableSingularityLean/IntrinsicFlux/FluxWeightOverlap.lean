/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxWeightDisk
import RemovableSingularityLean.IntrinsicFlux.FluxWeightDistance
import RemovableSingularityLean.IntrinsicFlux.FluxWeightCount
import RemovableSingularityLean.IntrinsicFlux.FluxTurnCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform overlap of the averaging disks

§5. The intrinsic Lipschitz bound compares all radii
at a common point. Lifting a chord in a single larger graph turns
intrinsic separation into Euclidean separation at that scale.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal NNReal RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "D" => intrinsicEDist


theorem flux_weight_overlap :
    ∃ N : ℕ, ∀ {S V K P : Set E3} {H d k : ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ},
    embedded_surface S → FluxTurnSelection S V K H d k P A T →
    let r := fun p => fluxRadius S P d k p / 1048576
    ∀ (Q : Finset E3) (x : E3), (↑Q : Set E3) ⊆ S ∩ V →
    (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → E (r p + r q) ≤ D S p q) →
    (∀ p ∈ Q, D S p x ≤ E (64 * r p)) → Q.card ≤ N := by
  obtain ⟨N,hN⟩ := flux_weight_count
  refine ⟨N,?_⟩
  intro S V K P H d k A T hs hsel r Q x hQ hsep hnear
  rcases Q.eq_empty_or_nonempty with h0 | ⟨z,hz⟩
  · simp [h0]
  have hpos (p) (hp : p ∈ Q) : 0 < r p :=
    div_pos (((flux_turn_curvature hs hsel).2.1 p (hQ hp)).1) (by norm_num)
  have hr := hpos z hz
  obtain ⟨i,u,C,hG⟩ := flux_weight_disk hs hsel (hQ hz)
    (by positivity : 0 < 1024 * r z) le_rfl
  obtain ⟨_,_,_,_,_,_,_,hlip,_⟩ := hsel
  have hb (p) (hp : p ∈ Q) :
      r z / 2 ≤ r p ∧ D S z p ≤ E (192 * r z) := by
    have h := (intrinsicEDist_triangle S z x p).trans
      (add_le_add (hnear z hz) ((intrinsicEDist_comm S x p).trans_le (hnear p hp)))
    have hrp := hpos p hp
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    have h' := (hlip _ (hQ hz) _ (hQ hp)).trans h
    rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
    obtain ⟨ha,hb⟩ := abs_le.mp h'
    refine ⟨?_,h.trans (ENNReal.ofReal_le_ofReal ?_)⟩ <;>
      unfold r at ha hb hr ⊢ <;> linarith only [ha,hb,hr]
  have hd (p) (hp : p ∈ Q) : D S z p < E (1024 * r z) :=
    (hb p hp).2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  refine hN Q z (r z) hr ?_ ?_
  · intro p hp
    have h := (edist_le_intrinsicEDist S z p).trans (hb p hp).2
    rwa [edist_dist,dist_comm,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  intro p hp q hq hne
  have h := (hsep p hp q hq hne).trans
    (flux_weight_distance hG (hQ hp).1 (hQ hq).1 (hd p hp) (hd q hq))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  linarith only [h,(hb p hp).1,(hb q hq).1]

end RemovableSingularityLean.IntrinsicFlux
