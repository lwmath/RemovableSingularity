/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxEnergyAE
import RemovableSingularityLean.IntrinsicFlux.FluxRayContinuous
import RemovableSingularityLean.IntrinsicFlux.FluxTraceIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxCoreCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The surface energy bound on one minimizing cell

§5. For the fan and radial estimates in
FluxTurnCells, the surface integral of both defect moments on the cell
is bounded by the energy of the same locally Lipschitz test there.
The same energy controls the arclength integral on its core circle.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory

/-- Arclength integral of the weighted test along the parametrized core circle. -/
@[expose] noncomputable def fluxCircleTrace (s f : E3 → ℝ) (γ : ℝ → E3) : ℝ≥0∞ :=
  ∫⁻ θ in Ioc (-π) π, E (f (γ θ) ^ 2 * (‖deriv γ θ‖ / s (γ θ)))

theorem flux_cell_energy {S U P : Set E3} {p a b : E3} {d k δ H : ℝ} {A : Q → E3 × E3}
    {j₀ : Q → ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hPS : P ⊆ S) (hp' : p ∈ P) (hk : 0 < k) (hd : 0 < d) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π))
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hcov : ∀ y, y ≠ p → fluxEnvelope S P d k y = fluxCost S d k p y →
      fluxEnvelope S P d k y < ⊤ → fluxRadius S P d k y < 2*d →
      ∃ T ∈ Ioo 0 (2*d), ∃ φ ∈ Ioc (-π) π, (A (T,φ)).1 = y ∧ D S p y = E T)
    (hreg : ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      ∃ G : E3 → Q, G (A q).1 = q ∧ ContDiffAt ℝ 1 G (A q).1 ∧
        ∀ᶠ y in 𝓝[S] (A q).1, (A (G y)).1 = y) :
    let l := k * R S d p / 20
    let s := fluxRadius S P d k
    let J := fluxParams S P d k p A
    let X := fun q => (A q).1
    let C := 65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H)
    (∀ θ ∈ Ioc (-π) π, let γ := fun t => (A (t,θ)).1
        let j := fun t => j₀ (t,θ)
        (∀ t ∈ Ico 0 (2*d), let L := fderiv ℝ (fun y => (A y).1) (t,θ)
          ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
          ⟪L (0,1), L (0,1)⟫ = j t ^ 2 ∧ t/2 ≤ j t) ∧
        ∃ T ∈ Ico (2*l) (2*d),
          (∀ t ∈ Ico 0 (2*d), s (γ t) = l + t ↔ t ≤ T) ∧
          γ T ∈ fluxInterface S s ∧
          (∀ t ∈ Ioo 0 T, γ t ∉ fluxInterface S s ∧ fluxIncoming S s (γ t) = {(A (t,θ)).2}) ∧
          (∀ t ∈ Ioo 0 T, fluxError S s (γ t) = fluxPolarError A l (t,θ)) ∧
          ∀ {f : ℝ → ℝ} {L : ℝ≥0}, LipschitzOnWith L f (Icc l T) →
            let u := fluxError S s
            let q := fun t => gapBaseCurvature S (γ t)
            f l ^ 2 * (j l / l) +
              (∫ t in l..T, j t * (f t ^ 2 * (|u (γ t)| / s (γ t) + u (γ t) ^ 2))) ≤
              (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H)) *
                ∫ t in l..T, j t * ((deriv f t)^2 + (1 + q t ^ 2) * f t ^ 2)) →
    let Γ := fun θ => X (l,θ)
    BijOn Γ (Ioc (-π) π) {x ∈ S | D S p x = E l} ∧
    (∀ θ ∈ Ioc (-π) π, 0 < ‖deriv Γ θ‖ ∧ s (Γ θ) = l + l) ∧
    ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
      E svAreaFactor * fluxCircleTrace s f Γ ≤
        E C * (∫⁻ y in X '' J, fluxEnergy S f y ∂surfaceMeasure E3) ∧
      (∫⁻ y in X '' J, fluxMoments S s f y ∂surfaceMeasure E3) ≤
        E C * ∫⁻ y in X '' J, fluxEnergy S f y ∂surfaceMeasure E3 := by
  intro l s J X C hfan Γ
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp'))) (by norm_num)
  have hsmall : 2*l < 2*d := by
    obtain ⟨_,T,hT,_⟩ := hfan 0 ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos.le⟩
    exact hT.1.trans_lt hT.2
  have hlt : l < 2*l := by linarith only [hl]
  have hmin (θ) (h : θ ∈ Ioc (-π) π) :
      s (Γ θ) = l + l ∧ fluxIncoming S s (Γ θ) = {(A (l,θ)).2} := by
    obtain ⟨_,T,hT,hstop,_,hint,_⟩ := hfan θ h
    have hu := hlt.trans_le hT.1
    exact ⟨(hstop l ⟨hl.le,hu.trans hT.2⟩).mpr hu.le,(hint l ⟨hl,hu⟩).2⟩
  obtain ⟨hbij,hderiv⟩ := flux_core_circle hs hp ho hPS hp' hk hd hsep hδ hA h0 hinj hcov hsmall hmin
  have hjl (θ) (h : θ ∈ Ioc (-π) π) : ‖deriv Γ θ‖ = j₀ (l,θ) ∧ 0 < j₀ (l,θ) := by
    obtain ⟨_,_,he,hb⟩ := (hfan θ h).1 l ⟨hl.le,hlt.trans hsmall⟩
    have he' : deriv Γ θ = fderiv ℝ X (l,θ) (0,1) := (hderiv θ h).deriv
    have hpos := (half_pos hl).trans_le hb
    rw [real_inner_self_eq_norm_sq] at he
    rw [he']
    exact ⟨(sq_eq_sq₀ (norm_nonneg _) hpos.le).mp he,hpos⟩
  refine ⟨hbij,fun θ h => ⟨(hjl θ h).2.trans_eq (hjl θ h).1.symm,(hmin θ h).1⟩,?_⟩
  intro f hf
  have hc : 0 ≤ C := by
    unfold C
    positivity
  have hm : MeasurableSet J := by
    obtain ⟨K,hK,he⟩ := flux_params_sigma hs hp' hk hδ hA (fun θ => congrArg Prod.fst (h0 θ))
    unfold J
    exact he ▸ MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hsub : J ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π :=
    fun _ h => ⟨⟨hl.trans h.1.1.1,h.1.1.2⟩,h.1.2⟩
  have hgram (q) (h : q ∈ J) : let L := fderiv ℝ X q
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧ 0 < ⟪L (0,1), L (0,1)⟫ := by
    obtain ⟨ha,hb,hj,hlow⟩ := (hfan q.2 h.1.2).1 q.1 ⟨(hsub h).1.1.le,(hsub h).1.2⟩
    exact ⟨ha,hb,(sq_pos_of_pos ((half_pos (hsub h).1.1).trans_le hlow)).trans_eq hj.symm⟩
  obtain ⟨hg,hder⟩ := flux_energy_ae hs hδ hA hm hsub hgram hf (fun q h => hreg q (hsub h).1)
  have hrays : ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ∃ T, T < 2*d ∧
      (∀ t ∈ Ico 0 (2*d), s (X (t,θ)) = l + t ↔ t ≤ T) ∧
      E (f (Γ θ)^2 * (j₀ (l,θ) / l)) ≤
        E C * (∫⁻ t in Ioc l T, fluxEnergy S f (X (t,θ)) * E (j₀ (t,θ))) ∧
      (∫⁻ t in Ioc l T, fluxMoments S s f (X (t,θ)) * E (j₀ (t,θ))) ≤
        E C * ∫⁻ t in Ioc l T, fluxEnergy S f (X (t,θ)) * E (j₀ (t,θ)) := by
    filter_upwards [hder] with θ hθ' hθ
    obtain ⟨hj,T,hT,hstop,_,_,he,hr⟩ := hfan θ hθ
    refine ⟨T,hT.2,hstop,?_⟩
    have ht : l ≤ T := by linarith only [hl,show 2*l ≤ T from hT.1]
    obtain ⟨hjc,hpos,hv⟩ := flux_ray_continuous (θ := θ) (j := fun t => j₀ (t,θ))
      hδ hA hl hT.2 (fun t h => (hj t h).2.2)
    obtain ⟨⟨L,hL⟩,hk'⟩ := flux_ray_test (θ := θ) hs hδ hA hl hT.2 hf
    refine flux_ray_moments (γ := fun t => X (t,θ)) hl ht hc hjc hpos hL hk' hv ?_ ?_ (hr hL)
    · intro t h
      have hu := hl.trans h.1
      exact ⟨(hstop t ⟨hu.le,h.2.trans hT.2⟩).mpr h.2.le,he t ⟨hu,h.2⟩⟩
    rw [ae_restrict_iff' measurableSet_Ioc]
    rw [← (flux_params_slice (A := A) (P := P) (p := p) (k := k) hθ hT.2 hl hstop).1]
    exact hθ'
  constructor
  · have hz (θ) : (A (0,θ)).1 = p := congrArg Prod.fst (h0 θ)
    refine flux_trace_integral (j := j₀) (g := fluxEnergy S f) (C := E C)
      (w := fun θ => E (f (Γ θ)^2 * (‖deriv Γ θ‖ / s (Γ θ)))) hs hp ho hδ hA h0 hinj
      (flux_params_sigma hs hp' hk hδ hA hz) hsub
      (fun _ h => flux_params_distance hs hPS hp' hk hδ hA hz h)
      (fun q h => (hfan q.2 h.1.2).1 q.1 ⟨(hsub h).1.1.le,(hsub h).1.2⟩) hg ?_
    filter_upwards [hrays] with θ hr hθ
    obtain ⟨T,hT,hstop,htr,_⟩ := hr hθ
    rw [(flux_params_slice (A := A) (P := P) (p := p) (k := k) hθ hT hl hstop).1,
      (hjl θ hθ).1,(hmin θ hθ).1]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (hjl θ hθ).2.le hl (le_add_of_nonneg_right hl.le))
      (sq_nonneg _))).trans htr
  refine flux_cell_turn (j := j₀) (g := fluxEnergy S f) (C := E C)
    hs hp ho hPS hp' hk hδ hA h0 hinj hl ?_ hf.continuousOn hg ?_
  · intro θ hθ
    obtain ⟨hj,T,hT,hstop,_,_,he,_⟩ := hfan θ hθ
    exact ⟨hj,T,hT.2,hstop,he⟩
  filter_upwards [hrays] with θ hr hθ
  obtain ⟨T,hT,hstop,_,hle⟩ := hr hθ
  exact ⟨T,hT,hstop,hle⟩

end RemovableSingularityLean.IntrinsicFlux
