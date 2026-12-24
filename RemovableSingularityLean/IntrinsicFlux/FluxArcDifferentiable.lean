/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenSum
import RemovableSingularityLean.IntrinsicFlux.FluxTurnDifferential
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Differentiability of a Lipschitz test along almost every level

§5. Slice the polar exceptional set at fixed radial
time and translate the time by the offset of each fan. On each
regular slice the oriented arclength change carries the exceptional
angles to a null set of arc parameters.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria

local notation "Q" => ℝ × ℝ

private theorem flux_arc_clock_ae {a : ℝ ≃o ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (ha : Differentiable ℝ a) (b : ℝ) {P : ℝ → Prop} (hp : ∀ᵐ θ : ℝ, P θ) :
    ∀ᵐ u : ℝ, P (ε * a.symm (u+b)) := by
  let F := fun θ => a (ε*θ) - b
  have hd : Differentiable ℝ F :=
    (ha.comp (differentiable_id.const_mul ε)).sub_const b
  have hn : volume (F '' {θ | ¬ P θ}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hd.differentiableOn (ae_iff.mp hp)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with u hu
  by_contra h
  apply hu
  refine ⟨_,h,?_⟩
  rcases hε with rfl | rfl <;> simp [F]

theorem flux_arc_differentiable {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f) :
    ∀ᵐ r : ℝ, ∀ i, ∀ᵐ u : ℝ, u ∈ Ioo 0 (L i r) → DifferentiableWithinAt ℝ f S (g i (r,u)) := by
  let Z := fluxContributing S P V d k
  let l := fun p : Z => k * cappedRadius S d p / 20
  have hz : Z.Finite := hsel.1.subset fun _ hp => hp.1
  let _ := hz.fintype
  have hfan : ∀ᵐ r : ℝ, ∀ p : Z, ∀ᵐ θ : ℝ, θ ∈ fluxLevelAngles (l p) r (T p) →
      DifferentiableWithinAt ℝ f S (A p (r-l p,θ)).1 := by
    refine ae_all_iff.mpr fun p => ?_
    let J := massBeforeCut (fluxParams S P d k p (A p))
    obtain ⟨hm,he,_,hslice⟩ := flux_level_slice hs hd hk hsel p.property
    have hdiff := flux_turn_differential hs hproper ho hd hd' hk hK hsel p.property
      hν hG hsmall hGauss hf
    dsimp only at hdiff
    rw [Measure.restrict_congr_set he] at hdiff
    have h : ∀ᵐ q ∂(volume.prod volume : Measure Q), q ∈ J →
        DifferentiableWithinAt ℝ f S (A p q).1 :=
      (ae_restrict_iff' hm).mp (hdiff.mono fun _ h => h.1)
    filter_upwards [(measurePreserving_sub_right volume (l p)).quasiMeasurePreserving.ae
      (Measure.ae_ae_of_ae_prod h)] with r hr
    filter_upwards [hr] with θ hθ hmem
    exact hθ ((Set.ext_iff.mp (hslice r).1 θ).mpr hmem)
  filter_upwards [hfan] with r hr
  rintro ⟨p,n⟩
  by_cases hL : 0 < L (p,n) r
  · obtain ⟨_,hends,hpoint⟩ := ((ha.2 p).2 r).2.2.1 n
    have ht := (hends hL).2.2.2.2.1
    obtain ⟨hε,hform,hor⟩ := ha.1.1 p
    have ha' : Differentiable ℝ (a p r) := by
      obtain ⟨d',_,he,hd',_⟩ :=
        flux_level_unit hs hproper ho hd hk hsel p.property (ν := ν) (θ := 0) hε ht hor
      have heq : a p r = d' := by
        ext u
        rw [hform,ite_eq_left ht,he]
        simp only [zero_add]
      rw [heq]
      exact fun u => (hd' u).differentiableAt
    let B := a p r (b (p,n) r)
    filter_upwards [flux_arc_clock_ae hε ha' B (hr p)] with u hu hmem
    obtain ⟨⟨θ,hθ,he⟩,hg,_⟩ := hpoint u hmem
    dsimp only at hg
    rw [hg]
    apply hu
    change ε p * (a p r).symm (u+B) ∈ fluxLevelAngles (l p) r (T p)
    change a p r (ε p*θ) = u+B at he
    rw [← he,OrderIso.symm_apply_apply]
    rcases hε with h | h <;> simpa [h] using hθ
  exact ae_of_all _ fun _ h => (hL (h.1.trans h.2)).elim

end RemovableSingularityLean.IntrinsicFlux
