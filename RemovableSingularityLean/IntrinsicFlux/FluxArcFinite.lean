/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcMatching

/-!
# Finitely many positive arcs at a regular level

§5. The endpoints lie among the finitely many
seam points or the finitely many transverse cuts. This does not
require a lower bound for arc lengths uniform across levels.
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

theorem flux_arc_finite {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) :
    let Z := fluxContributing S P V d k
    ∀ᵐ r : ℝ, {i : ↥Z × ℕ | 0 < L i r}.Finite := by
  intro Z
  let l := fun p => k * cappedRadius S d p / 20
  let τ := fun p => fluxClosedStop (T p)
  let y := fun p θ => (A p (τ p θ,θ)).1
  have hm := (flux_arc_matching hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha).2
  have hZ : Z.Finite := hsel.1.subset fun _ h => h.1
  let _ := hZ.fintype
  filter_upwards [hm,flux_arc_classify hs hproper ho hd hk hsel ha,
    flux_level_fans hs hproper ho hd hk hsel] with r hmatch hcl hr
  have hf := finite_iUnion fun p : Z =>
    (((hr.2.2 p).1.image (y p)).insert (A p (r-l p,π)).1)
  apply hf.of_injOn _ hmatch.1
  intro i hi
  refine mem_iUnion.mpr ⟨i.1,?_⟩
  rcases (hcl i hi).1.2.2 with ⟨_,_,he,_⟩|⟨hθ,ht,hx,_⟩
  · exact Or.inl he
  exact Or.inr ⟨_,⟨Ioo_subset_Icc_self hθ,ht⟩,hx.symm⟩

end RemovableSingularityLean.IntrinsicFlux
