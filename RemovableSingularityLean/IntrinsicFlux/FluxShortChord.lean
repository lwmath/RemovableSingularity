/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxUnitChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Short chords at the scale of the starting radius

§5. The curvature control in the same intrinsic ball
at the first point applies to both radial segments, including the
segment traced backwards from a neighboring point.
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
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_flow_length {γ W : ℝ → E3} {a c : ℝ} (hac : a ≤ c)
    (hg : ∀ t ∈ Icc a c, MassUnitAt S γ W t) :
    D S (γ a) (γ c) ≤ E (c-a) := by
  have hh := mass_unit_distance (γ := fun r => γ (r - -a)) (V := fun r => W (r - -a))
    (sub_nonneg.mpr hac) (fun u h => MassUnitAt.shift (hg _ ⟨by linarith only [h.1],
      by linarith only [h.2]⟩))
  simpa only [sub_neg_eq_add,zero_add,sub_add_cancel] using hh

theorem flux_short_chord (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {x : E3} (hx : x ∈ S ∩ V) {r b u : ℝ} (hr : 0 < r) (he : fluxRadius S P d k x = r)
    (hu : 0 < u) (hub : u = b*r) (hur : 3*u ≤ r/4)
    {γ W : ℝ → E3} {a c w : ℝ} (hw : w ∈ Icc a c) (hac : c-a = u)
    (hg : ∀ t ∈ Icc a c, MassUnitAt S γ W t) (ha : D S x (γ a) ≤ E (2*u)) :
    ‖γ c - γ a - u • W w‖ ≤ 4*b*u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hrad,_⟩ := hsel
  have h := (hrad (1/4) ⟨by norm_num,le_rfl⟩).2 x hx
  dsimp only at h
  rw [he] at h
  have hA (t) (ht : t ∈ Icc a c) : gapBaseCurvature S (γ t) ≤ 4/r := by
    have hdist := flux_flow_length ht.1 (fun s hs' => hg s ⟨hs'.1,hs'.2.trans ht.2⟩)
    have hle : D S x (γ t) ≤ E (1/4*r) := by
      refine (intrinsicEDist_triangle S x (γ a) _).trans ((add_le_add ha hdist).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr ht.1)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [ht.2,hac,hur])
    rw [le_div_iff₀ hr]
    linarith only [h.2.2.2.2.2.1 _ (hg t ht).1 hle]
  have hc := flux_flow_chord hs (by positivity : 0 ≤ 4/r) hw hg hA
  rw [hac] at hc
  refine hc.trans_eq ?_
  rw [hub]
  field_simp

end RemovableSingularityLean.IntrinsicFlux
