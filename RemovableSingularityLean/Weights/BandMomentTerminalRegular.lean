/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentFanProfile
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnContinuous
import Mathlib.Analysis.Calculus.Rademacher
import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Ring

/-!
# Integrable terminal flux of a continuous vector field

§7. The derivative of the angular trace is the sum
of two continuous columns with the first multiplied by the
derivative of the Lipschitz stopping time.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal RealInnerProductSpace NNReal

local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1
local notation "I" => Icc (-π) π

theorem band_moment_terminal_continuous {S V : Set E3} {f : E3 → ℝ} {Y : E3 → E3}
    (ho : ∀ x ∈ V, V ∈ 𝓝[S] x) (hf : ContinuousOn f S) (hy : ContinuousOn Y V)
    (hz : ∀ x ∈ S, x ∉ V → f =ᶠ[𝓝[S] x] fun _ => 0) :
    ContinuousOn (fun x => f x^2 • Y x) S := by
  intro x hx
  by_cases hv : x ∈ V
  · exact ((hf x hx).pow 2).smul ((hy x hv).mono_of_mem_nhdsWithin (ho x hv))
  refine (continuousWithinAt_const (b := (0:E3))).congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [hz x hx hv] with y he
  simp [he]

private theorem band_moment_terminal_pair {X : Q → E3} {τ : ℝ → ℝ} {L : ℝ≥0}
    {B : ℝ → E3} (hb : ContinuousOn B I) (ht : LipschitzOnWith L τ I)
    (hx : ∀ θ ∈ I, ContDiffAt ℝ 1 X (τ θ,θ)) :
    IntervalIntegrable (fun θ => ⟪B θ,deriv (fun φ => X (τ φ,φ)) θ⟫) volume (-π) π := by
  have hp := neg_le_self Real.pi_pos.le
  let c := fun (q : Q) θ => ⟪B θ,D X (τ θ,θ) q⟫
  have hc (q) : ContinuousOn (c q) I := by
    refine hb.inner (𝕜 := ℝ) (fun θ hθ => ?_)
    exact (((hx θ hθ).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).comp_continuousWithinAt (f := fun t => (τ t,t))
        ((ht.continuousOn.prodMk continuousOn_id) θ hθ)
  have ha : AbsolutelyContinuousOnInterval τ (-π) π :=
    (show LipschitzOnWith L τ (uIcc (-π) π) by rwa [uIcc_of_le hp]).absolutelyContinuousOnInterval
  have h₁ := ha.intervalIntegrable_deriv.continuousOn_mul
    (show ContinuousOn (c (1,0)) (uIcc (-π) π) by rw [uIcc_of_le hp]; exact hc _)
  have h₂ : IntervalIntegrable (c (0,1)) volume (-π) π := (hc _).intervalIntegrable_of_Icc hp
  refine (h₁.add h₂).congr_ae ?_
  rw [uIoc_of_le hp,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [ht.ae_differentiableWithinAt_of_mem (μ := volume)] with θ hd hθ
  have h := Ioo_subset_Icc_self hθ
  have hτ := (hd h).differentiableAt (Icc_mem_nhds hθ.1 hθ.2)
  have he : deriv (fun φ => X (τ φ,φ)) θ = D X (τ θ,θ) (deriv τ θ,1) :=
    ((hx θ h).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq θ
      (hτ.hasDerivAt.prodMk (hasDerivAt_id' _)) rfl |>.deriv
  have hu : (deriv τ θ,1) = deriv τ θ • ((1,0) : Q) + (0,1) := by ext <;> simp
  simp only [c,he,hu,map_add,map_smul,inner_add_right,real_inner_smul_right]
  ring

theorem band_moment_terminal_regular {S W V K P : Set E3} {H d k : ℝ}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ} {ν : E3 → E3}
    {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w)
    (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0:E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hν : ∀ x ∈ S, ContinuousWithinAt ν S x ∧ ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {f : E3 → ℝ} {Y : E3 → E3} (hy : ContinuousOn (fun x => f x^2 • Y x) S)
    {ψ : ℝ → ℝ} (hψ : ∀ t, 0 < ψ t) (hψ' : ContinuousOn ψ (Ioi 0))
    {p : E3} (hp' : p ∈ fluxContributing S P V d k) (ε : ℝ) :
    let s := fluxRadius S P d k
    let r := fun x v => s x * exp (fluxCoreWeight S P d k x * fluxIntrinsicRatio F S x v)
    let y := fun θ => (A p (fluxClosedStop (T p) θ,θ)).1
    let v := fun θ => (A p (fluxClosedStop (T p) θ,θ)).2
    IntervalIntegrable (fun θ => ε * (f (y θ)^2 * (ψ (r (y θ) (v θ))/ψ (s (y θ))-1) *
      ⟪tubeCross (ν (y θ)) (Y (y θ)),deriv y θ⟫)) volume (-π) π := by
  intro s r y v
  let τ := fluxClosedStop (T p)
  let u := k * cappedRadius S d p / 20
  let z := fun θ => (τ θ,θ)
  obtain ⟨hA,_,hc,ht⟩ := flux_turn_continuous hs hp ho hd hk hsel hp'
  obtain ⟨L,hτ⟩ := (flux_turn_lipschitz hs hp ho hd hk hsel hp').1
  have hu : 0 < u := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp'.1).1)) (by norm_num)
  have hz : ContinuousOn z I := hc.prodMk continuousOn_id
  have hX : ContinuousOn y I := fun θ hθ =>
    (hA _ (ht θ hθ).2.1 θ).2.fst.continuousAt.comp_continuousWithinAt (f := z) (hz θ hθ)
  have hm : MapsTo y I S := fun θ hθ => (ht θ hθ).2.2.2.1.1.1
  have hsc : ContinuousOn (fun θ => s (y θ)) I :=
    (continuousOn_const (c := u) |>.add hc).congr fun θ hθ => (ht θ hθ).2.2.1
  have hpos (θ) (hθ : θ ∈ I) : 0 < s (y θ) :=
    (add_pos hu (ht θ hθ).2.1.1).trans_eq (ht θ hθ).2.2.1.symm
  have hw : ContinuousOn (fun θ => fluxCoreWeight S P d k (y θ)) I := by
    refine (flux_radius_cut.1.continuous.comp_continuousOn (hc.div_const u)).congr ?_
    intro θ hθ
    obtain ⟨_,hi,he,h,_⟩ := ht θ hθ
    exact band_moment_fan_core (θ := θ) hs hd hk hsel hp'
      ⟨hi.1.le,hi.2⟩ ⟨h.1.1,h.2⟩ he
  have hr : ContinuousOn (fun θ => fluxIntrinsicRatio F S (y θ) (v θ)) I :=
    fun θ hθ => (band_moment_fan_ratio (q := z θ) hl hh hF hell hs hd' hK hsel hν
      hp' (ht θ hθ).2.1).continuousAt.comp_continuousWithinAt (f := z) (hz θ hθ)
  have hr' : ContinuousOn (fun θ => r (y θ) (v θ)) I := hsc.mul (Real.continuous_exp.comp_continuousOn (hw.mul hr))
  have ha := ((hψ'.comp hr' (fun θ hθ => mul_pos (hpos θ hθ) (exp_pos _))).div
    (hψ'.comp hsc (fun θ hθ => hpos θ hθ)) (fun _ _ => (hψ _).ne')).sub
    (continuousOn_const (c := (1:ℝ)))
  have hn : ContinuousOn ν S := fun x hx => (hν x hx).1
  have hB := ((continuousOn_const (c := ε)).mul ha).smul
    ((tubeCrossL.continuous.comp_continuousOn (hn.comp hX hm)).clm_apply (hy.comp hX hm))
  have hi := band_moment_terminal_pair (X := fun q => (A p q).1) hB hτ
    (fun θ hθ => (hA _ (ht θ hθ).2.1 θ).2.fst)
  refine hi.congr_ae (ae_of_all _ fun θ => ?_)
  change ⟪(ε * (ψ (r (y θ) (v θ))/ψ (s (y θ))-1)) •
    tubeCrossL (ν (y θ)) (f (y θ)^2 • Y (y θ)),deriv y θ⟫ = _
  rw [map_smul,tubeCrossL_apply,real_inner_smul_left,real_inner_smul_left]
  ring

end RemovableSingularityLean.Weights
