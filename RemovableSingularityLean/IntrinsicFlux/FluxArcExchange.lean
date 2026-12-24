/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngleExchange
public import RemovableSingularityLean.IntrinsicFlux.FluxInterfaceTrace
import RemovableSingularityLean.IntrinsicFlux.FluxAngleImages
import Mathlib.Tactic.Choose

/-!
# Exchanging the two arrivals along the regular interface

§5. Refine the injective arcs by the two angular
charts. Each side is measured with its own polar Jacobian. Compare
the weight on one side with the weight on the other before summing,
including when both labels have the same center.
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
local notation "R" => cappedRadius
local notation "D" => intrinsicEDist

open Function

/-- Positive part of a signed weight carried by a terminal label. -/
@[expose] noncomputable def fluxLabelWeight (A : E3 → Q → E3 × E3)
    (T : E3 → ℝ → ℝ) (U : E3 × ℝ → ℝ) (p : E3) (θ : ℝ) : ℝ≥0∞ :=
  E (U (p,θ) * fluxPolarDensity (A p) (T p θ,θ))

/-- Total positive part over the selected angular intervals. -/
@[expose] noncomputable def fluxLabelSum (Z : Set E3) (A : E3 → Q → E3 × E3)
    (T : E3 → ℝ → ℝ) (U : E3 × ℝ → ℝ) : ℝ≥0∞ :=
  ∑' p : Z, ∫⁻ θ in Ioc (-π) π, fluxLabelWeight A T U p θ

theorem flux_arc_exchange {S Z : Set E3} {s f : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {ι : Type} [Countable ι] {γ : ι → ℝ → E3} {I : ι → Set ℝ}
    {G : E3 × ℝ → E3 → Q} {l : E3 → ℝ}
    (htr : FluxArcTransfer S Z s A T) (harc : FluxTraceArcs S s f γ I)
    (U V : E3 × ℝ → ℝ) :
    let M := {x ∈ fluxInterface S s | ¬ fluxVertex S s x ∧ f x ≠ 0}
    let Y := fluxEndpoint A T
    let J := Z ×ˢ Ioc (-π) π
    InjOn Y J →
    (∀ q ∈ J, FluxAngleChart S s (A q.1) (T q.1 q.2,q.2) (G q)) →
    (∀ q ∈ J, s (Y q).1 = l q.1 + T q.1 q.2) →
    (∀ x ∈ M,
      let F := {q ∈ J | (Y q).1 = x}
      BijOn (fun q => (Y q).2) F (fluxIncoming S s x) ∧
      ∃ q r, q ≠ r ∧ F = {q,r}) →
    (∀ z : Z, ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π →
      (U (z,θ) ≠ 0 ∨ V (z,θ) ≠ 0) → (Y (z,θ)).1 ∈ M) →
    (∀ q ∈ J, ∀ r ∈ J, q ≠ r → (Y q).1 = (Y r).1 → (Y q).1 ∈ M → U q ≤ V r) →
    fluxLabelSum Z A T U ≤ fluxLabelSum Z A T V := by
  intro M Y J hi hc hl h ha huv
  obtain ⟨hu,hd,hg⟩ := harc
  change (⋃ i, γ i '' I i) = M at hu
  have hm (i) (t) (ht : t ∈ I i) : γ i t ∈ M := hu ▸ mem_iUnion.mpr ⟨i,t,ht,rfl⟩
  choose B p a he hdis hB using fun i =>
    flux_side_partition f htr (hg i).1 (hg i).2.1 (hg i).2.2.1 (hg i).2.2.2
      (fun t ht => h _ (hm i t ht))
  have hs (i n) : B i n ⊆ I i := he i ▸ subset_iUnion (B i) n
  let C := fun j : ι × ℕ => B j.1 j.2
  let Γ := fun j : ι × ℕ => γ j.1
  have hcov : (⋃ j, Γ j '' C j) = M := by
    rw [iUnion_prod']
    simp only [Γ,C,← image_iUnion,he]
    exact hu
  have hsep : Pairwise (Disjoint on fun j => Γ j '' C j) := by
    rintro ⟨i,n⟩ ⟨j,m⟩ hne
    by_cases hij : i = j
    · subst j
      apply disjoint_left.mpr
      rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,heq⟩
      have he' : u = t := (hg i).2.2.1 (hs i m hu) (hs i n ht) heq
      subst u
      exact disjoint_left.mp (hdis i (show n ≠ m from fun h => hne (Prod.ext rfl h))) ht hu
    exact (hd hij).mono (image_mono (hs i n)) (image_mono (hs j m))
  have hsum (W : E3 × ℝ → ℝ) (hw : W = U ∨ W = V) :=
    flux_angle_images (p := fun j => p j.1 j.2) (a := fun j => a j.1 j.2)
      (Y := fun q => (Y q).1) (fluxLabelWeight A T W) hcov hsep
      (fun j => ⟨(hB j.1 j.2).1,(hg j.1).2.2.1.mono (hs j.1 j.2)⟩)
      (fun j => (hB j.1 j.2).2.1) (fun j => (hB j.1 j.2).2.2.1)
      (fun j => (hB j.1 j.2).2.2.2.1) (fun j => (hB j.1 j.2).2.2.2.2.1) (by
        intro z
        filter_upwards [ha z] with θ hθ ht hn
        have hne : W (z,θ) ≠ 0 := by
          intro hz
          exact hn (by simp [fluxLabelWeight,hz])
        exact hθ ht (hw.elim (fun h => Or.inl (h ▸ hne)) (fun h => Or.inr (h ▸ hne))))
  unfold fluxLabelSum
  rw [← hsum U (Or.inl rfl),← hsum V (Or.inr rfl)]
  refine tsum_le_tsum ?_
  rintro ⟨i,n⟩
  obtain ⟨hI,hp,he',hinj,_⟩ := hB i n
  let q := fun b t => (p i n b,a i n b t)
  have hq (b) (t) (ht : t ∈ B i n) : q b t ∈ J ∧ (Y (q b t)).1 = γ i t :=
    ⟨⟨(hp b).1,(he' t ht b).1⟩,(he' t ht b).2⟩
  have hex (b c : Bool) (hne : b ≠ c) :
      (∫⁻ θ in a i n b '' B i n, fluxLabelWeight A T U (p i n b) θ) ≤
        ∫⁻ θ in a i n c '' B i n, fluxLabelWeight A T V (p i n c) θ := by
    refine flux_angle_exchange (p := p i n b) (p' := p i n c) (l := l (p i n b))
      (l' := l (p i n c)) hi hc hI ((hg i).2.2.1.mono (hs i n)) (hp b).2 (hp c).2
      (fun t ht => (hg i).2.2.2 t (hs i n ht)) ?_ U V ?_
    · intro t ht
      obtain ⟨hb,hb'⟩ := hq b t ht
      obtain ⟨hc',hc''⟩ := hq c t ht
      exact ⟨hb,hc',fun heq => hne (hinj t ht heq),hb',hc'',
        (congrArg s hb'.symm).trans (hl _ hb),(congrArg s hc''.symm).trans (hl _ hc')⟩
    intro t ht
    obtain ⟨hb,hb'⟩ := hq b t ht
    obtain ⟨hc',hc''⟩ := hq c t ht
    exact huv _ hb _ hc' (fun heq => hne (hinj t ht heq)) (hb'.trans hc''.symm)
      (hb'.symm ▸ hm i t (hs i n ht))
  exact (add_le_add (hex true false (by decide)) (hex false true (by decide))).trans_eq
    (add_comm _ _)


end RemovableSingularityLean.IntrinsicFlux
