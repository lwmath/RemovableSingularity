/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxTurnExchange
import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
import RemovableSingularityLean.IntrinsicFlux.FluxTurnContinuous
import RemovableSingularityLean.Weights.BandMomentClamp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exchanging signed terminal fluxes on a fan

§7. The pointwise jump counts both terminal labels.
Remove that factor of two by truncating with the same density on
both sides of each regular interface.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "Θ" => Ioc (-π) π

private theorem band_moment_exchange_base {S W V K P : Set E3} {H d k : ℝ}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    {p : E3} (hp' : p ∈ fluxContributing S P V d k) :
    IntegrableOn (fun θ => f (fluxEndpoint A T (p,θ)).1 ^ 2 *
      fluxPolarDensity (A p) (T p θ,θ)) Θ := by
  let τ := fluxClosedStop (T p)
  let v := fun θ => (τ θ,θ)
  let X := fun z => (A p z).1
  obtain ⟨hA,_,hc,ht⟩ := flux_turn_continuous hs hp ho hd hk hsel hp'
  have hv : ContinuousOn v (Icc (-π) π) := hc.prodMk continuousOn_id
  have hx : ContinuousOn (X ∘ v) (Icc (-π) π) := fun θ hθ =>
    (hA _ (ht θ hθ).2.1 θ).2.fst.continuousAt.comp_continuousWithinAt (f := v) (hv θ hθ)
  have hy : ContinuousOn (fluxPolarDensity (A p) ∘ v) (Icc (-π) π) := by
    intro θ hθ
    have hg : ContinuousAt (fluxPolarDensity (A p)) (v θ) :=
      (((hA _ (ht θ hθ).2.1 θ).2.fst.continuousAt_fderiv (by norm_num)).clm_apply
        continuousAt_const).norm
    exact hg.comp_continuousWithinAt (f := v) (hv θ hθ)
  have hm := (((hf.continuousOn.comp hx (fun θ hθ => (ht θ hθ).2.2.2.1.1.1)).pow 2).mul hy)
  have he := (flux_turn_lipschitz hs hp ho hd hk hsel hp').2.2.1
  refine ((hm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
    ?_ measurableSet_Ioc
  intro θ hθ
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply,v,X,τ,he hθ,fluxEndpoint]

theorem band_moment_exchange {S W V K P : Set E3} {H d k : ℝ}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (u : E3 × ℝ → ℝ) (w : E3 → ℝ) :
    let Z := fluxContributing S P V d k
    let J := Z ×ˢ Θ
    let Y := fluxEndpoint A T
    let s := fluxRadius S P d k
    ∀ g : Z → ℝ → ℝ,
    (∀ p, IntervalIntegrable (g p) volume (-π) π) →
    (∀ p, ∀ᵐ θ ∂volume.restrict Θ,
      g p θ = u (p,θ) * fluxPolarDensity (A p) (T p θ,θ)) →
    (∀ q ∈ J, f (Y q).1 = 0 → u q = 0 ∧ w (Y q).1 = 0) →
    (∀ q ∈ J, ∀ r ∈ J, q ≠ r → (Y q).1 = (Y r).1 →
      ¬ fluxVertex S s (Y q).1 → f (Y q).1 ≠ 0 → |u q + u r| ≤ 2*w (Y q).1) →
    E |∑' p : Z, ∫ θ in -π..π, g p θ| ≤ fluxTraceSum Z A T w := by
  intro Z J Y s g hg he hz hpair
  have hZ : Z.Finite := hsel.1.subset fun _ h => h.1
  let _ := hZ.fintype
  let j := fun (p : Z) θ => fluxPolarDensity (A p) (T p θ,θ)
  let b := fun (p : Z) θ => f (Y (p,θ)).1 ^ 2 * j p θ
  have hb (p : Z) : IntegrableOn (b p) Θ :=
    band_moment_exchange_base hs hp ho hd hk hsel hf p.property
  have hj (p : Z) (θ) : 0 ≤ j p θ := norm_nonneg _
  have hab (a : ℝ) (ha : a = 1 ∨ a = -1) :
      E (a * ∑' p : Z, ∫ θ in -π..π, g p θ) ≤ fluxTraceSum Z A T w := by
    let G := fun p θ => a * g p θ
    have hg' (p : Z) : IntegrableOn (G p) Θ := (hg p).1.const_mul _
    have hi : a * (∑' p : Z, ∫ θ in -π..π, g p θ) = ∑' p, ∫ θ in Θ, G p θ := by
      rw [← tsum_mul_left]
      refine tsum_congr fun p => ?_
      rw [intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
      exact (integral_const_mul a _).symm
    rw [hi]
    refine band_moment_clamp_sum hg' hb ?_ ?_
    · intro p
      filter_upwards [he p,ae_restrict_mem measurableSet_Ioc] with θ he' hθ
      refine ⟨mul_nonneg (sq_nonneg _) (hj p θ),?_⟩
      intro hx
      unfold G
      rw [he']
      rcases mul_eq_zero.mp hx with h|h
      · rw [(hz (p,θ) ⟨p.property,hθ⟩ (sq_eq_zero_iff.mp h)).1,zero_mul,mul_zero]
      rw [show fluxPolarDensity (A p) (T p θ,θ) = 0 from h,mul_zero,mul_zero]
    intro n B c
    let z := fun q => n * f (Y q).1 ^ 2
    let v := fun q => max (-(z q)) (min (z q) (a * u q))
    let label := fun q => z q + v q
    let other := fun q => z q - v q + 2*w (Y q).1
    have h := flux_turn_exchange hs hd hk hsel hf hbuf label other (by
      intro q hq h0
      obtain ⟨h₁,h₂⟩ := hz q hq h0
      change f (Y q).1 = 0 at h0
      simp only [label,other,z,v,h0,h₁,h₂]
      simp) (by
      intro q hq r hr hne heq hn h0
      have hh := hpair q hq r hr hne heq hn h0
      have hw : 0 ≤ w (Y q).1 := by linarith only [hh,abs_nonneg (u q + u r)]
      have ha' : a*u q + a*u r ≤ 2*w (Y q).1 := by
        rcases ha with ha | ha <;> rw [ha] <;> linarith only [abs_le.mp hh]
      change (Y q).1 = (Y r).1 at heq
      unfold label other v z
      rw [← heq]
      exact band_moment_clamp_pair (by positivity) hw ha')
    have hc (p : Z) (θ) (he' : g p θ = u (p,θ) * j p θ) :
        B p θ = z (p,θ)*j p θ ∧ c p θ = v (p,θ)*j p θ := by
      have hB : B p θ = z (p,θ)*j p θ := (mul_assoc _ _ _).symm
      refine ⟨hB,?_⟩
      unfold c v G
      rw [hB,he',← mul_assoc a,max_mul_of_nonneg _ _ (hj p θ),
        min_mul_of_nonneg _ _ (hj p θ),neg_mul]
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · refine tsum_congr fun p => lintegral_congr_ae ?_
      filter_upwards [he p] with θ hθ
      obtain ⟨hB,hc'⟩ := hc p θ hθ
      rw [hB,hc',← add_mul]
      rfl
    unfold fluxTraceSum
    rw [← ENNReal.tsum_mul_left,← tsum_add]
    refine tsum_le_tsum fun p => ?_
    have hB : IntegrableOn (B p) Θ := (hb p).const_mul _
    have hi' : IntegrableOn (c p) Θ := hB.neg.sup (hB.inf (hg' p))
    have hm : AEMeasurable (fun θ => E (B p θ - c p θ)) (volume.restrict Θ) :=
      (hB.sub hi').aemeasurable.ennreal_ofReal
    unfold fluxScalarTrace
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left' hm]
    refine lintegral_mono_ae ?_
    filter_upwards [he p] with θ hθ
    obtain ⟨hB',hc'⟩ := hc p θ hθ
    change E ((z (p,θ) - v (p,θ) + 2*w (Y (p,θ)).1) * j p θ) ≤
      E (B p θ - c p θ) + E 2 * E (w (Y (p,θ)).1 * j p θ)
    rw [hB',hc',← sub_mul,add_mul,mul_assoc (2:ℝ),← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_add_le
  rcases abs_choice (∑' p : Z, ∫ θ in -π..π, g p θ) with h|h
  · rw [h]
    simpa only [one_mul] using hab 1 (Or.inl rfl)
  rw [h]
  simpa only [neg_one_mul] using hab (-1) (Or.inr rfl)

end RemovableSingularityLean.Weights
