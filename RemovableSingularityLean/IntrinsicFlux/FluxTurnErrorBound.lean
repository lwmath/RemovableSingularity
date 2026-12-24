/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxMargin
import RemovableSingularityLean.IntrinsicFlux.FluxCorrected
import RemovableSingularityLean.IntrinsicFlux.FluxQuarter
import RemovableSingularityLean.IntrinsicFlux.FluxPolarCancel
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import RemovableSingularityLean.OneSidedCurvature.MassFlowJacobi
import Mathlib.Tactic.Linarith

/-!
# Pointwise error along the open part of a turn

The contributing center has room for every ray of length less
than twice the cap. The radius comparison at an interior point
therefore supplies the curvature lower bound on the final quarter
of the shifted segment. The Jacobi estimate controls the defect
also on the annulus above half the core radius at §5.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry OneSidedCurvature
open scoped Real RealInnerProductSpace

local notation "Q" => ℝ × ℝ

private theorem flux_polar_defect_bound {S U : Set E3} {p a b : E3} {A : Q → E3 × E3}
    {d δ G l θ t : ℝ} (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ φ, A (0,φ) = (p,rayDirection a b φ))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hceil : ∀ u ∈ Ico 0 (2*d), massGauss S (A (u,θ)).1 ≤ G)
    (hl : 0 < l) (ht : t ∈ Ioo (l/2) (2*d))
    (hcomp : l+t ≤ 5/4 * cappedRadius S d (A (t,θ)).1) :
    |fluxPolarError A l (t,θ)| ≤ 6 / (l+t) := by
  let γ := fun u => (A (u,θ)).1
  let K := fun u => massGauss S (γ u)
  obtain ⟨J,M,hjac⟩ := hA.jacobi hδ (mul_pos two_pos hd) hs hp ho h0 ha hb hab
  obtain ⟨hj,hm,_,he⟩ := hjac θ
  let j := fun u => J (u,θ)
  let m := fun u => M (u,θ)
  have hi {u} (hu : u ∈ Ico 0 (2*d)) : Icc 0 u ⊆ Ico 0 (2*d) :=
    fun _ hv => ⟨hv.1,hv.2.trans_lt hu.2⟩
  have hc {u} (hu : u ∈ Ico 0 (2*d)) : G * u^2 ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2.le 2) hG).trans hsmall
  have ht' : t ∈ Ico 0 (2*d) := ⟨((half_pos hl).trans ht.1).le,ht.2⟩
  have hrate : fluxPolarError A l (t,θ) = fluxDefect j m l t := by
    refine flux_polar_rate (j := j) (m := m) hs hp ho hδ hA ⟨(half_pos hl).trans ht.1,ht.2⟩ ?_ l
    intro u hu
    obtain ⟨hdj,_,h₁,h₂,h₃⟩ := he u hu
    refine ⟨h₁,h₂,h₃,hdj,?_⟩
    exact mass_jacobi_lower (j := j) (d := m) (K := K) hj hm
      (fun r hr => (he r (hi hu hr)).1) (fun r hr => (he r (hi hu hr)).2.1)
      hG (fun r hr => hceil r (hi hu hr)) (hc hu) u (right_mem_Icc.mpr hu.1)
  have hlast : ∀ u ∈ Icc (t - (l+t)/4) t, -(8 / (l+t)^2) ≤ K u := by
    refine flux_last_quarter (γ := γ) (V := fun u => (A (u,θ)).2) hs hd
      (by linarith only [hl,ht.1]) (add_pos hl ((half_pos hl).trans ht.1)) hcomp ?_
    exact fun u hu => (hA u ⟨(neg_lt_zero.mpr hδ).trans_le hu.1,hu.2.trans_lt ht.2⟩ θ).1
  rw [hrate]
  exact (flux_corrected_bounds (j := j) (m := m) (K := K) hj hm
    (fun u hu => (he u (hi ht' hu)).1) (fun u hu => (he u (hi ht' hu)).2.1)
    hG (fun u hu => hceil u (hi ht' hu)) (hc ht') hl
    (by linarith only [hl,ht.1]) hlast).2.2.2.1

theorem flux_annulus_error_bound {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {p : E3} (hp : p ∈ fluxContributing S P V d k) :
    let l := k * cappedRadius S d p / 20
    let s := fluxRadius S P d k
    ∀ θ ∈ Ioc (-π) π, ∀ t ∈ Ioo (l/2) (T p θ),
      (A p (t,θ)).1 ∈ S ∩ V ∧ |fluxError S s (A p (t,θ)).1| ≤ 6 / s (A p (t,θ)).1 := by
  intro l s θ hθ t ht
  obtain ⟨_,hPK,_,_,_,_,hbnd,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨⟨a,b,δ,hδ,ha,hb,hab,hA,h0,_⟩,_,_,_,hstop⟩ := hfan p hp
  obtain ⟨hT,hrad,_,_,herr⟩ := hstop θ hθ
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num)
  have ht' : t ∈ Ico 0 (2*d) := ⟨((half_pos hl).trans ht.1).le,ht.2.trans hT.2⟩
  have hpos : ‖p‖ < 1 / 4 := mem_ball_zero_iff.mp (hK (hPK hp.1).2)
  obtain ⟨w,hw,hmarg,hw'⟩ := hp.2
  have hV := flux_margin hd hw hmarg (fun z hz => ⟨(hbnd z hz).1,(hbnd z hz).2.2.1⟩) hw'
  have hu (u) (h : u ∈ Ico 0 (2*d)) := (hA u ⟨(neg_lt_zero.mpr hδ).trans_le h.1,h.2⟩ θ).1
  have hdist (u) (h : u ∈ Ico 0 (2*d)) : dist (A p (u,θ)).1 p ≤ u := by
    have he := mass_unit_distance (γ := fun v => (A p (v,θ)).1) (V := fun v => (A p (v,θ)).2)
      h.1 (fun v hv => hu v ⟨hv.1,hv.2.trans_lt h.2⟩)
    rw [show (A p (0,θ)).1 = p from congrArg Prod.fst (h0 θ)] at he
    have hle := (edist_le_intrinsicEDist _ _ _).trans he
    rwa [edist_dist,ENNReal.ofReal_le_ofReal_iff h.1,dist_comm] at hle
  have hceil (u) (h : u ∈ Ico 0 (2*d)) : massGauss S (A p (u,θ)).1 ≤ G := by
    refine hGauss _ (hu u h).1 (mem_closedBall.mpr ((dist_triangle _ p _).trans ?_))
    rw [dist_zero_right]
    linarith only [hdist u h,hpos,h.2,hd']
  have hrad' : s (A p (t,θ)).1 = l + t := (hrad t ht').mpr ht.2.le
  have hx : (A p (t,θ)).1 ∈ S ∩ V :=
    ⟨(hu t ht').1,hV (mem_closedBall.mpr ((hdist t ht').trans ht'.2.le))⟩
  refine ⟨hx,?_⟩
  rw [herr t ⟨(half_pos hl).trans ht.1,ht.2⟩,hrad']
  exact flux_polar_defect_bound hs hproper ho hd hδ hA h0 ha hb hab hG hsmall hceil hl
    ⟨ht.1,ht'.2⟩ (hrad'.symm.trans_le (hbnd _ hx).2.2.1)

theorem flux_turn_error_bound {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {p : E3} (hp : p ∈ fluxContributing S P V d k) :
    let l := k * cappedRadius S d p / 20
    let s := fluxRadius S P d k
    ∀ θ ∈ Ioc (-π) π, ∀ t ∈ Ioo l (T p θ),
      (A p (t,θ)).1 ∈ S ∩ V ∧ |fluxError S s (A p (t,θ)).1| ≤ 6 / s (A p (t,θ)).1 := by
  intro l s θ hθ t ht
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp.1).1)) (by norm_num)
  exact flux_annulus_error_bound hs hproper ho hd hd' hk hK hsel hG hsmall hGauss hp θ hθ t
    ⟨(half_lt_self hl).trans ht.1,ht.2⟩

end RemovableSingularityLean.IntrinsicFlux
