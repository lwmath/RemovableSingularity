/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTieTrace
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Orientation of a level at a transverse corner

§5. Project both endpoint derivatives onto
the same incoming direction. Exchanging the arrivals reverses the
oriented tangent to the interface, while both angular speeds are
positive. Thus one oriented level arc ends where the other begins.
The two arrivals may come from the same center.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ

theorem flux_level_sign {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) :
    let Z := fluxContributing S P V d k
    let τ := fun p => fluxClosedStop (T p)
    let s := fluxRadius S P d k
    let y := fun p θ => (A p (τ p θ,θ)).1
    let b := fun p θ => (A p (τ p θ,θ)).2
    ∀ ε : Z → ℝ, (∀ p, ε p = 1 ∨ ε p = -1) →
    (∀ p : Z, ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      let R := D (fun z => (A p z).1) q
      let e := fluxOrientedFrame (ν (A p q).1) (A p q).2
      R (1,0) = e 0 ∧ R (0,1) = (ε p * ‖R (0,1)‖) • e 1 ∧
        ⟪R (0,1),e 1⟫ = ε p * ‖R (0,1)‖ ∧ q.1/2 ≤ ‖R (0,1)‖) →
    ∀ p r : Z, ∀ θ ∈ Ioo (-π) π, ∀ φ ∈ Ioo (-π) π,
      y p θ = y r φ → b p θ ≠ b r φ → ¬ fluxVertex S s (y p θ) →
      deriv (τ p) θ ≠ 0 → (ε p * deriv (τ p) θ) * (ε r * deriv (τ r) φ) < 0 := by
  intro Z τ s y b ε hε hor
  let j := fun p θ => fluxPolarDensity (A p) (τ p θ,θ)
  have hside (p : Z) (θ : ℝ) (hθ : θ ∈ Ioo (-π) π) (hnv : ¬ fluxVertex S s (y p θ)) :
      b p θ ∈ fluxIncoming S s (y p θ) ∧ 0 < j p θ ∧
      ∀ c ∈ fluxIncoming S s (y p θ), b p θ ≠ c →
      ∀ u ∈ fluxIncoming S s (y p θ),
        ε p * deriv (τ p) θ = j p θ * ⟪u,fluxTieTangent (ν (y p θ)) (b p θ) c⟫ := by
    obtain ⟨hA,_,_,ht⟩ := flux_turn_continuous hs hproper ho hd hk hsel p.property
    obtain ⟨_,_,he,_,_,_,_,hreg⟩ := flux_turn_lipschitz hs hproper ho hd hk hsel p.property
    obtain ⟨hτ,_,_,_,_,hb,_⟩ := hreg θ hθ hnv
    have hi := (ht θ (Ioo_subset_Icc_self hθ)).2.1
    let q := (τ p θ,θ)
    let X := fun z => (A p z).1
    obtain ⟨hr,ha,_,hj⟩ := hor p q hi
    refine ⟨hb,(half_pos hi.1).trans_le hj,?_⟩
    intro c hc hne u hu
    have hx : y p θ ∈ S ∩ closedBall (0 : E3) (1/2) := by
      have h := flux_terminal_half hs hproper ho hd hd' hk hK hsel p.property hν
        (Ioo_subset_Ioc_self hθ)
      rw [← he (Ioo_subset_Ioc_self hθ)] at h
      exact h
    obtain ⟨g,hg,hgν⟩ := flux_normal_chart hs hx.1 (hν _ hx).1 (hν _ hx).2
    have hn := (gap_local_normal_eventually hg).self_of_nhds.2.1
    obtain ⟨hb',htb⟩ := flux_incoming_frame hs hg hb
    obtain ⟨hc',htc⟩ := flux_incoming_frame hs hg hc
    have hX : DifferentiableAt ℝ X q := (hA _ hi θ).2.fst.differentiableAt one_ne_zero
    have hy : HasDerivAt (y p) (D X q (deriv (τ p) θ,1)) θ :=
      hX.hasFDerivAt.comp_hasDerivAt_of_eq θ
        ((hτ.differentiableAt one_ne_zero).hasDerivAt.prodMk (hasDerivAt_id' θ)) rfl
    have hv : deriv (y p) θ = deriv (τ p) θ • b p θ +
        (ε p * j p θ) • tubeCross (ν (y p θ)) (b p θ) := by
      have ht' : (deriv (τ p) θ,1) = deriv (τ p) θ • ((1,0) : Q) + (0,1) := by simp
      change D X q (1,0) = b p θ at hr
      change D X q (0,1) = (ε p * j p θ) • tubeCross (ν (y p θ)) (b p θ) at ha
      rw [hy.deriv,ht',map_add,map_smul,hr,ha]
    have hspeed (v) (hv : v ∈ fluxIncoming S s (y p θ)) :
        ⟪v,deriv (y p) θ⟫ = deriv (τ p) θ :=
      flux_tie_speed hs hproper ho hd hk hsel p.property θ hθ hnv v hv
    rw [hgν.self_of_nhdsWithin hx.1] at hv ⊢
    have hw := flux_tie_tangent hn hb' hc' htb htc hne (hε p) hv (hspeed c hc)
    have h := congrArg (fun w : E3 => ⟪u,w⟫) hw
    simpa only [real_inner_smul_right,hspeed u hu] using h
  intro p r θ hθ φ hφ hy hne hnv hdτ
  obtain ⟨hb,hj,hp⟩ := hside p θ hθ hnv
  obtain ⟨hc,hk',hr⟩ := hside r φ hφ (hy ▸ hnv)
  rw [← hy] at hc hr
  have h₁ := hp _ hc hne _ hb
  have h₂ := hr _ hb hne.symm _ hb
  rw [flux_tie_reverse _ (b p θ) (b r φ),inner_neg_right] at h₂
  have hε₀ : ε p ≠ 0 := by
    rcases hε p with h | h
    · exact h.trans_ne one_ne_zero
    exact h.trans_ne (neg_ne_zero.mpr one_ne_zero)
  have hw := (mul_ne_zero_iff.mp (h₁ ▸ mul_ne_zero hε₀ hdτ)).2
  rw [h₁,h₂,mul_mul_mul_comm,mul_neg,mul_neg,neg_lt_zero]
  exact mul_pos (mul_pos hj hk') (mul_self_pos.mpr hw)

end RemovableSingularityLean.IntrinsicFlux
