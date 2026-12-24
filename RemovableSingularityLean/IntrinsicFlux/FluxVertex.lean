/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxActive
import RemovableSingularityLean.IntrinsicFlux.FluxTriple

/-!
# Local isolation of all multiple ties

§5. Vertices are defined by three distinct incoming directions,
without a choice of branch labels. The finite family controls every
triple in one neighborhood, including triples inactive at its center.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "G" => gapBaseGradient

variable {S : Set E3} {s : E3 → ℝ} {x : E3} {C : Set (E3 → ℝ)}

/-- A point with three or more incoming directions. -/
@[expose] def fluxVertex (S : Set E3) (s : E3 → ℝ) (x : E3) : Prop :=
  ∃ a ∈ fluxIncoming S s x, ∃ b ∈ fluxIncoming S s x, ∃ c ∈ fluxIncoming S s x,
    a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem flux_isolated (hs : embedded_surface S) (hx : x ∈ S) (hC : C.Finite)
    (hu : ∀ u ∈ C, ∀ v ∈ C, u x = v x → G S u x = G S v x → u = v)
    (hm : ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, s y = u y) ∧
      ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖G S u y‖ = 1 ∧ s y ≤ u y)
    (ha : ∀ᶠ y in 𝓝[S] x, ∀ v, v ∈ fluxIncoming S s y ↔
      ∃ u ∈ C, s y = u y ∧ G S u y = v) :
    ∀ᶠ y in 𝓝[S] x, fluxVertex S s y → y = x := by
  have hh (u) (h : u ∈ C) := (hm.self_of_nhdsWithin hx).2 u h
  have hout (u) (h : u ∈ C) (v) (h' : v ∈ C) (hne : u x ≠ v x) :
      ∀ᶠ y in 𝓝[S] x, u y ≠ v y := by
    have hc := (hh u h).1.continuousAt.sub (hh v h').1.continuousAt
    exact (hc.eventually_ne (sub_ne_zero.mpr hne)).filter_mono nhdsWithin_le_nhds |>.mono
      fun _ hy => sub_ne_zero.mp hy
  have ht : ∀ᶠ y in 𝓝[S] x, ∀ u ∈ C, ∀ v ∈ C, ∀ w ∈ C,
      u ≠ v → u ≠ w → v ≠ w → u y = v y → u y = w y → y = x := by
    refine (eventually_all_finite hC).mpr fun u h => (eventually_all_finite hC).mpr fun v h' =>
      (eventually_all_finite hC).mpr fun w h'' => ?_
    by_cases huv : u = v
    · exact Eventually.of_forall fun _ h => (h huv).elim
    by_cases huw : u = w
    · exact Eventually.of_forall fun _ _ h => (h huw).elim
    by_cases hvw : v = w
    · exact Eventually.of_forall fun _ _ _ h => (h hvw).elim
    by_cases he : u x = v x
    · by_cases hf : u x = w x
      · have hv := flux_triple hs hx ((hh u h).1.differentiableAt (by decide))
          ((hh v h').1.differentiableAt (by decide)) ((hh w h'').1.differentiableAt (by decide))
          (hh u h).2.1 (hh v h').2.1 (hh w h'').2.1
          (fun e => huv (hu _ h _ h' he e)) (fun e => huw (hu _ h _ h'' hf e))
          (fun e => hvw (hu _ h' _ h'' (he.symm.trans hf) e)) he hf
        exact hv.mono fun _ hy _ _ _ => hy
      exact (hout u h w h'' hf).mono fun _ hy _ _ _ _ h => (hy h).elim
    exact (hout u h v h' he).mono fun _ hy _ _ _ h => (hy h).elim
  filter_upwards [ht,ha] with y ht' ha'
  rintro ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩
  obtain ⟨u,h,h1,rfl⟩ := (ha' a).mp ha
  obtain ⟨v,h',h2,rfl⟩ := (ha' b).mp hb
  obtain ⟨w,h'',h3,rfl⟩ := (ha' c).mp hc
  exact ht' u h v h' w h'' (by rintro rfl; exact hab rfl)
    (by rintro rfl; exact hac rfl) (by rintro rfl; exact hbc rfl)
    (h1.symm.trans h2) (h1.symm.trans h3)

end RemovableSingularityLean.IntrinsicFlux
