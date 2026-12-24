/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnDomain
import RemovableSingularityLean.IntrinsicFlux.FluxNormalImplicit
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A single signed height for the spherical turn

§7. Project pointwise onto the sheet containing the
return. The intrinsic distance to that moving center stays small
on a neighborhood of the point. Uniqueness therefore identifies
the choice with the implicit function on the initial surface.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist

variable {S : Set E3} {N Y : E3 → E3} {x : E3} {l b : ℝ} {a : E3 → ℝ}

/-- The signed distance along the initial normal to the chosen sheet.
No condition is imposed outside the open domain of the projection. -/
@[expose] def FullTurnSheet (S : Set E3) (Y N : E3 → E3) (l b : ℝ) (a : E3 → ℝ) : Prop :=
  ∀ x ∈ fullTurnDomain S Y N l b,
    let q := x + a x • N x
    q ∈ S ∧ D S (Y x) q ≤ E (8*dist x (Y x)) ∧ |a x| ≤ 9*dist x (Y x) ∧
      ‖N x - N q‖ ≤ 17*b ∧ 1/2 ≤ ⟪N q,N x⟫

theorem full_turn_sheet (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ p ∈ S, euclideanUnitNormal S p (N p))
    (hl : 0 < l) (hb : b ∈ Ioc (0:ℝ) (1/65536)) (Y : E3 → E3) :
    ∃ a : E3 → ℝ, FullTurnSheet S Y N l b a := by
  have hex (p : E3) : ∃ t : ℝ, p ∈ fullTurnDomain S Y N l b →
      p + t • N p ∈ S ∧ D S (Y p) (p + t • N p) ≤ E (8*dist p (Y p)) ∧
        |t| ≤ 9*dist p (Y p) ∧ ‖N p - N (p + t • N p)‖ ≤ 17*b ∧
        1/2 ≤ ⟪N (p + t • N p),N p⟫ := by
    by_cases h : p ∈ fullTurnDomain S Y N l b
    · obtain ⟨hy,_,hr,_,hdy,hd,hN⟩ := full_turn_domain_end h
      obtain ⟨t,ht⟩ := (full_turn_hit hs hp hc hn h.1 hy hr hl hdy hb hd hN).1
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose a ha using hex
  exact ⟨a,ha⟩

private theorem full_turn_sheet_near (hp : proper_in S P₀)
    (hl : 0 < l) (hb : b ∈ Ioc (0:ℝ) (1/65536))
    (hx : x ∈ fullTurnDomain S Y N l b) {q : E3} (hd : D S (Y x) q ≤ E (8*dist x (Y x))) :
    D S (Y x) q < E (l*‖Y x‖/2048) := by
  obtain ⟨hy,_,_,_,_,hxy,_⟩ := full_turn_domain_end hx
  have hr : 0 < ‖Y x‖ := norm_pos_iff.mpr (hp.1 hy).2
  refine hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
  linarith only [hxy,mul_le_mul_of_nonneg_right hb.2 (mul_pos hl hr).le,mul_pos hl hr]

/-- Every local solution through the selected endpoint agrees with
the same signed height on a surface neighborhood. -/
private theorem full_turn_sheet_agree (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ p ∈ S, euclideanUnitNormal S p (N p))
    (hl : 0 < l) (hb : b ∈ Ioc (0:ℝ) (1/65536)) (hY : Continuous Y)
    (ha : FullTurnSheet S Y N l b a) (hx : x ∈ fullTurnDomain S Y N l b)
    {g : E3 → ℝ} (hg : ContinuousWithinAt g S x) (he : g x = a x)
    (hgS : ∀ᶠ p in 𝓝[S] x, p + g p • N p ∈ S) :
    g =ᶠ[𝓝[S] x] a := by
  let X := fun p => p + g p • N p
  have ht : Tendsto X (𝓝[S] x) (𝓝[S] (X x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_id.add (hg.smul (hc _ hx.1)),hgS⟩
  have hY' : Tendsto Y (𝓝[S] x) (𝓝[S] (Y x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hY.continuousWithinAt,hx.2.mono fun _ h => h.1⟩
  have hX : X x ∈ S := hgS.self_of_nhdsWithin hx.1
  have hy := (full_turn_domain_end hx).1
  have hX' : D S (Y x) (X x) < E (l*‖Y x‖/2048) := by
    unfold X
    rw [he]
    exact full_turn_sheet_near hp hl hb hx (ha x hx).2.1
  have h₁ := (mass_distance_continuous hs (Y x) (Y x) hy).tendsto.comp hY'
  have h₂ := (mass_distance_continuous hs (Y x) (X x) hX).tendsto.comp ht
  have h₃ : Tendsto (fun p => E (l*‖Y p‖/2048)) (𝓝[S] x) (𝓝 (E (l*‖Y x‖/2048))) :=
    ENNReal.tendsto_ofReal ((hY.continuousWithinAt.tendsto.norm.const_mul l).div_const _)
  have he' := (h₁.add h₂).eventually_lt h₃ (by rw [intrinsicEDist_self hy,zero_add]; exact hX')
  filter_upwards [full_turn_domain_open hx,hgS,he'] with p hp' hmem hu
  obtain ⟨hy,_,hr,_,hdy,hd,hN⟩ := full_turn_domain_end hp'
  obtain ⟨hq,hD,_⟩ := ha p hp'
  refine (full_turn_hit hs hp hc hn hp'.1 hy hr hl hdy hb hd hN).2 _ _ hmem hq ?_
    (full_turn_sheet_near hp hl hb hp' hD)
  refine (intrinsicEDist_triangle S (Y p) (Y x) (X p)).trans_lt ?_
  rw [intrinsicEDist_comm S (Y p) (Y x)]
  exact hu

theorem full_turn_sheet_local (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ p ∈ S, euclideanUnitNormal S p (N p))
    (hl : 0 < l) (hb : b ∈ Ioc (0:ℝ) (1/65536)) (hY : Continuous Y)
    (ha : FullTurnSheet S Y N l b a) (hx : x ∈ fullTurnDomain S Y N l b) :
    (∃ g : E3 → ℝ, ContDiffAt ℝ 1 g x ∧ g =ᶠ[𝓝[S] x] a ∧
      ∀ᶠ p in 𝓝[S] x, p + g p • N p ∈ S) ∧
    (a x = 0 → ∀ᶠ p in 𝓝[S] x, a p = 0) := by
  obtain ⟨hq,_,_,_,hcos⟩ := ha x hx
  have hν (p) (hp : p ∈ S) :
      ContinuousWithinAt N S p ∧ ∀ᶠ q in 𝓝[S] p, euclideanUnitNormal S q (N q) :=
    ⟨hc p hp,eventually_mem_nhdsWithin.mono hn⟩
  obtain ⟨g,hg,he,hgS⟩ := flux_normal_implicit hs hx.1 hq rfl (hν _ hx.1) (hν _ hq)
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hcos).ne'
  refine ⟨⟨g,hg,full_turn_sheet_agree hs hp hc hn hl hb hY ha hx
    hg.continuousAt.continuousWithinAt he hgS,hgS⟩,?_⟩
  intro hz
  have hu := full_turn_sheet_agree (g := fun _ => 0) hs hp hc hn hl hb hY ha hx
    continuousWithinAt_const hz.symm (by simpa using (eventually_mem_nhdsWithin (a := x) (s := S)))
  exact hu.symm

end RemovableSingularityLean.StableRemoval
