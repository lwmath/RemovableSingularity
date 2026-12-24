/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTieForm
public import RemovableSingularityLean.IntrinsicFlux.FluxVertex
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import RemovableSingularityLean.IntrinsicFlux.FluxUnitNormal
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# A signed representative at a regular tie

§5. Choose one equation at the common position.
At a regular point the incoming direction fixes the other direction
uniquely. The two values on the same pair use the same local normal.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_incoming_frame {S : Set E3} {s g : E3 → ℝ} {x b : E3}
    (hs : embedded_surface S) (hg : defines_surface_at 2 g S x)
    (hb : b ∈ fluxIncoming S s x) :
    ‖b‖ = 1 ∧ ⟪gapLocalNormal g x,b⟫ = 0 := by
  obtain ⟨γ,V,rfl,rfl,hu,_⟩ := hb
  exact ⟨hu.self_of_nhds.2.1,(flux_unit_normal hs hg hu.self_of_nhds
    (hu.mono fun _ h => h.1)).1⟩

theorem flux_tie_representative {S : Set E3} (hs : embedded_surface S)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {B : Data → Cov} {M : ℝ} (hB : ContDiff ℝ ∞ B) (hm : 0 < M)
    (hM : ∀ p ∈ fluxFrames, ‖fluxAngularD B p‖ ≤ 2*M) (s f : E3 → ℝ) :
    ∃ u : E3 → E3 → ℝ, (∀ x b, f x = 0 → u x b = 0) ∧
      ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ¬ fluxVertex S s x →
      ∀ b ∈ fluxIncoming S s x, ∀ c ∈ fluxIncoming S s x, b ≠ c →
        |u x b + u x c| ≤ 2*(π*M) * (f x ^ 2 * gapBaseCurvature S x) ∧
        ∃ g : E3 → ℝ, defines_surface_at 2 g S x ∧ ν =ᶠ[𝓝[S] x] gapLocalNormal g ∧
          u x b = f x ^ 2 * fluxTieForm B g x b c := by
  choose! g hg he using fun x (hx : x ∈ S ∩ closedBall (0 : E3) (1/2)) =>
    flux_normal_chart hs hx.1 (hν x hx).1 (hν x hx).2
  have hex (x b : E3) (h : ∃ c ∈ fluxIncoming S s x, b ≠ c) :
      ∃ c ∈ fluxIncoming S s x, b ≠ c := h
  choose! r hr hr' using hex
  let u := fun x b => f x ^ 2 * fluxTieForm B (g x) x b (r x b)
  refine ⟨u,fun x b hx => by simp [u,hx],?_⟩
  intro x hx hn b hb c hc hne
  have ho {b c} (hb : b ∈ fluxIncoming S s x) (hc : c ∈ fluxIncoming S s x)
      (hne : b ≠ c) : r x b = c := by
    have h : ∃ c ∈ fluxIncoming S s x, b ≠ c := ⟨c,hc,hne⟩
    by_contra hne'
    exact hn ⟨b,hb,r x b,hr x b h,c,hc,hr' x b h,hne,hne'⟩
  have hg' := hg x hx
  obtain ⟨hb',ht⟩ := flux_incoming_frame hs hg' hb
  obtain ⟨hc',ht'⟩ := flux_incoming_frame hs hg' hc
  unfold u
  rw [ho hb hc hne,ho hc hb hne.symm,← mul_add,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine ⟨?_,g x,hg',he x hx,rfl⟩
  exact (mul_le_mul_of_nonneg_left (flux_tie_form hB hm hM hs hx.1 hx.2 hg'
    hb' hc' ht ht' hne) (sq_nonneg (f x))).trans_eq (by ring)


end RemovableSingularityLean.IntrinsicFlux
