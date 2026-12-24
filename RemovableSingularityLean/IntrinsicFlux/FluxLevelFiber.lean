/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelFans
import Mathlib.Tactic.Linarith

/-!
# Actual endpoints on the buffered levels

§5. A terminal label consists of both
the center and the angle. On a regular level the buffered interface
is finite. Each point has exactly two labels and distinct velocities,
and both branches lie strictly outside their core circles.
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

/-- Interface points with room to recover every competing label. -/
@[expose] def fluxLevelCorners (S V : Set E3) (s : E3 → ℝ) (d r : ℝ) : Set E3 :=
  {x ∈ fluxInterface S s | s x = r ∧ closedBall x (13/4*d) ⊆ V}

theorem flux_level_fiber {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T) :
    let Z := fluxContributing S P V d k
    let l := fun p => k * cappedRadius S d p / 20
    let τ := fun p => fluxClosedStop (T p)
    let s := fluxRadius S P d k
    let y := fun p θ => (A p (τ p θ,θ)).1
    let b := fun p θ => (A p (τ p θ,θ)).2
    ∀ᵐ r : ℝ, (∀ p ∈ P, r ≠ 2*l p) ∧ (fluxLevelCorners S V s d r).Finite ∧
      ∀ x ∈ fluxLevelCorners S V s d r, ¬ fluxVertex S s x ∧
        (∀ p : Z, ∀ θ ∈ Ioc (-π) π, y p θ = x →
          θ ∈ Ioo (-π) π ∧ l p + τ p θ = r ∧ 2*l p < r ∧
          ContDiffAt ℝ 1 (τ p) θ ∧ deriv (τ p) θ ≠ 0) ∧
        ∃ p q : Z, ∃ θ ∈ Ioc (-π) π, ∃ φ ∈ Ioc (-π) π,
          y p θ = x ∧ y q φ = x ∧ b p θ ≠ b q φ ∧
          ∀ a : Z, ∀ t ∈ Ioc (-π) π, y a t = x →
            (a = p ∧ t = θ) ∨ (a = q ∧ t = φ) := by
  intro Z l τ s y b
  have hh := flux_level_fans hs hproper ho hd hk hsel
  have he (p : Z) {θ} (hθ : θ ∈ Ioc (-π) π) : τ p θ = T p θ :=
    (flux_turn_lipschitz hs hproper ho hd hk hsel p.property).2.2.1 hθ
  have ht (p : Z) := (flux_turn_continuous hs hproper ho hd hk hsel p.property).2.2.2
  obtain ⟨hP,hPK,_,_,_,_,_,_,_,_,_,_,_,_,⟨hin,_,_,_,hpair⟩,_⟩ := hsel
  have hz : Z.Finite := hP.subset fun _ hp => hp.1
  let _ := hz.fintype
  let Y := fluxEndpoint A T
  have hy (p : Z) {θ} (hθ : θ ∈ Ioc (-π) π) : (Y (p,θ)).1 = y p θ := by
    unfold Y fluxEndpoint y
    dsimp only
    rw [he p hθ]
  filter_upwards [hh] with r h
  obtain ⟨hc,hn,hcut⟩ := h
  have hnv (x) (hx : x ∈ fluxLevelCorners S V s d r) : ¬ fluxVertex S s x :=
    hn x ⟨hx.1,hx.2.2 (mem_closedBall_self (by positivity))⟩ hx.2.1
  have hr (x) (hx : x ∈ fluxLevelCorners S V s d r) (p : Z) (θ)
      (hθ : θ ∈ Ioc (-π) π) (heq : y p θ = x) : l p + τ p θ = r :=
    (ht p θ (Ioc_subset_Icc_self hθ)).2.2.1.symm.trans ((congrArg s heq).trans hx.2.1)
  have hpairs (x) (hx : x ∈ fluxLevelCorners S V s d r) :=
    ((hpair x hx.1 hx.2.2).2 (hnv x hx)).1
  refine ⟨hc,?_,fun x hx => ⟨hnv x hx,?_,?_⟩⟩
  · have hf := finite_iUnion fun p : Z => (hcut p).1.image (y p)
    refine hf.subset ?_
    intro x hx
    obtain ⟨q,q₁,_,hq⟩ := hpairs x hx
    have hu := hq.symm ▸ (show q ∈ ({q,q₁} : Set (E3 × ℝ)) from by simp)
    obtain ⟨⟨hp,hθ⟩,hpos⟩ := hu
    let p : Z := ⟨q.1,hp⟩
    have hxy : y p q.2 = x := (hy p hθ).symm.trans hpos
    exact mem_iUnion.mpr ⟨p,q.2,⟨Ioc_subset_Icc_self hθ,hr x hx p _ hθ hxy⟩,hxy⟩
  · intro p θ hθ heq
    have hθ' := Ioc_subset_Icc_self hθ
    have he := hr x hx p θ hθ heq
    obtain ⟨hi,_,hτ,hd'⟩ := (hcut p).2 θ hθ' he
    have hl : 0 < l p := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK p.property.1).1)) (by norm_num)
    have hmin : 2*l p ≤ τ p θ := (ht p θ hθ').1.1
    exact ⟨hi,he,by linarith only [he,hl,hmin],hτ,hd'⟩
  obtain ⟨q,r,hne,hqr⟩ := hpairs x hx
  have hq := hqr.symm ▸ (show q ∈ ({q,r} : Set (E3 × ℝ)) from by simp)
  have hr := hqr.symm ▸ (show r ∈ ({q,r} : Set (E3 × ℝ)) from by simp)
  let p : Z := ⟨q.1,hq.1.1⟩
  let u : Z := ⟨r.1,hr.1.1⟩
  refine ⟨p,u,q.2,hq.1.2,r.2,hr.1.2,(hy p hq.1.2).symm.trans hq.2,
    (hy u hr.1.2).symm.trans hr.2,?_,?_⟩
  · intro heq
    apply hne
    refine hin hq.1 hr.1 (Prod.ext (hq.2.trans hr.2.symm) ?_)
    unfold b at heq
    rw [he p hq.1.2,he u hr.1.2] at heq
    exact heq
  intro a t ht hxt
  have hh : ((a : E3),t) ∈ ({q,r} : Set (E3 × ℝ)) := by
    rw [← hqr]
    exact ⟨⟨a.property,ht⟩,(hy a ht).trans hxt⟩
  rcases mem_insert_iff.mp hh with h|h
  · exact Or.inl ⟨Subtype.ext (congrArg Prod.fst h),congrArg Prod.snd h⟩
  have h' := mem_singleton_iff.mp h
  exact Or.inr ⟨Subtype.ext (congrArg Prod.fst h'),congrArg Prod.snd h'⟩

end RemovableSingularityLean.IntrinsicFlux
