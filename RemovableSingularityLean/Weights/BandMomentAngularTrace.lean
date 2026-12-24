/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAngularPair
public import RemovableSingularityLean.Weights.BandMomentFanProfile
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnFubini
import Mathlib.Analysis.Calculus.Rademacher
import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
import RemovableSingularityLean.IntrinsicFlux.FluxTurnContinuous
import RemovableSingularityLean.IntrinsicFlux.FluxSlice
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# The boundary layer on each chosen cell

§7. Pull the angular and radial coefficients back to
a single closed strip before taking limits. At a terminal tie, use
the actual arriving velocity of this cell.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal RealInnerProductSpace

local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1
local notation "I" => Icc (-π) π

theorem band_moment_angular_trace {S W V K P : Set E3} {H d k : ℝ}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ} {ν : E3 → E3}
    {F : E3 → E3 → ℝ} {l₀ : ℝ} (hl₀ : 0 < l₀)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l₀ * ‖w‖ ^ 2 ≤ D (D (F y)) n w w)
    (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0:E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hν : ∀ x ∈ S, ContinuousWithinAt ν S x ∧ ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {f : E3 → ℝ} {Y : E3 → E3} (hy : ContinuousOn (fun x => f x^2 • Y x) S)
    {ψ : ℝ → ℝ} (hψ : ∀ t, 0 < ψ t) (hψ' : ContinuousOn ψ (Ioi 0))
    {p : E3} (hp' : p ∈ fluxContributing S P V d k) (ε : ℝ) :
    let l := k * cappedRadius S d p / 20
    let τ := fluxClosedStop (T p)
    let X := fun z => (A p z).1
    let v := fun z => (A p z).2
    let η := fun z : Q => l + z.1
    let ρ := fun z => ψ (η z * exp (fluxRadiusCut (z.1/l) * fluxIntrinsicRatio F S (X z) (v z))) /
      ψ (η z) - 1
    let B := fun z => (ε * ρ z) • tubeCross (ν (X z)) (f (X z)^2 • Y (X z))
    let J := fluxParams S P d k p (A p)
    let a := fun z => ⟪B z,D X z (0,1)⟫
    let b := fun z => ⟪B z,D X z (1,0)⟫
    let w := fun n (z : Q) => bandMomentKernel l n (τ z.2 - z.1) * (a z + b z * deriv τ z.2)
    let s := fluxRadius S P d k
    let r := fun x u => s x * exp (fluxCoreWeight S P d k x * fluxIntrinsicRatio F S x u)
    let y := fun θ => X (τ θ,θ)
    let g := fun θ => ε * (f (y θ)^2 * (ψ (r (y θ) (v (τ θ,θ)))/ψ (s (y θ))-1) *
      ⟪tubeCross (ν (y θ)) (Y (y θ)),deriv y θ⟫)
    (∀ n, IntegrableOn (w n) J) ∧
      Tendsto (fun n => ∫ z in J, w n z) atTop (𝓝 (∫ θ in -π..π, g θ)) := by
  intro l τ X v η ρ B J a b w s r y g
  obtain ⟨hA,_,hc,ht⟩ := flux_turn_continuous hs hp ho hd hk hsel hp'
  obtain ⟨⟨L,hτ⟩,_,he,_⟩ := flux_turn_lipschitz hs hp ho hd hk hsel hp'
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp'.1).1)) (by norm_num)
  have hπ := neg_le_self Real.pi_pos.le
  obtain ⟨φ,hφ,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hπ) hc
  obtain ⟨c,hc₁,hc₂⟩ := exists_between (ht φ hφ).1.2
  have hm (θ) (h : θ ∈ I) : 2*l ≤ τ θ ∧ τ θ ≤ c :=
    ⟨(ht θ h).1.1,(hmax h).trans hc₁.le⟩
  let R := Icc l c ×ˢ I
  have hi (z) (hz : z ∈ R) : z.1 ∈ Ioo 0 (2*d) := ⟨hl.trans_le hz.1.1,hz.1.2.trans_lt hc₂⟩
  have hX (z) (hz : z ∈ R) : ContDiffAt ℝ 1 X z := (hA _ (hi z hz) z.2).2.fst
  have hX' : ContinuousOn X R := fun z hz => (hX z hz).continuousAt.continuousWithinAt
  have hx : MapsTo X R S := fun z hz => (hA _ (hi z hz) z.2).1.1
  have hη : ContinuousOn η R := continuousOn_const.add continuousOn_fst
  have hη' (z) (hz : z ∈ R) : 0 < η z := add_pos hl (hi z hz).1
  have hr : ContinuousOn (fun z => fluxIntrinsicRatio F S (X z) (v z)) R :=
    fun z hz => (band_moment_fan_ratio (q := z) hl₀ hh hF hell hs hd' hK hsel hν
      hp' (hi z hz)).continuousAt.continuousWithinAt
  have hu : ContinuousOn (fun z : Q => fluxRadiusCut (z.1 / l)) R :=
    flux_radius_cut.1.continuous.comp_continuousOn (continuousOn_fst.div_const l)
  have hρ : ContinuousOn ρ R :=
    ((hψ'.comp (hη.mul (Real.continuous_exp.comp_continuousOn (hu.mul hr))) (fun z hz => mul_pos (hη' z hz) (exp_pos _))).div
      (hψ'.comp hη hη') (fun _ _ => (hψ _).ne')).sub continuousOn_const
  have hn : ContinuousOn ν S := fun x h => (hν x h).1
  have hB : ContinuousOn B R := (continuousOn_const.mul hρ).smul
    ((tubeCrossL.continuous.comp_continuousOn (hn.comp hX' hx)).clm_apply (hy.comp hX' hx))
  have hcol (q : Q) : ContinuousOn (fun z => ⟪B z,D X z q⟫) R :=
    hB.inner (𝕜 := ℝ) (fun z hz => (((hX z hz).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt)
  have hsec (θ) (h : θ ∈ Ioc (-π) π) : {t | (t,θ) ∈ J} = Ioc l (τ θ) := by
    rw [show τ θ = T p θ from he h]
    have hfan := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hT,hstop,_⟩ := (hfan p hp').2.2.2.2 θ h
    exact (flux_params_slice h hT.2 hl hstop).1
  obtain ⟨hw,hl₁⟩ := band_moment_angular_pair hl
    (flux_turn_fubini hs hp ho hd hk hsel hp').1 (fun _ h => h.1.2) hτ hm hsec
    (hcol (0,1)) (hcol (1,0))
  refine ⟨hw,?_⟩
  have heq : (fun θ => a (τ θ,θ) + b (τ θ,θ) * deriv τ θ) =ᵐ[volume.restrict (uIoc (-π) π)] g := by
    rw [uIoc_of_le hπ,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hτ.ae_differentiableWithinAt_of_mem (μ := volume)] with θ hdθ hθ
    have h := Ioo_subset_Icc_self hθ
    have ht' := (hdθ h).differentiableAt (Icc_mem_nhds hθ.1 hθ.2)
    have hq : (τ θ,θ) ∈ R := ⟨⟨(le_mul_of_one_le_left hl.le one_le_two).trans
      (hm θ h).1,(hm θ h).2⟩,h⟩
    have hd' : deriv y θ = D X (τ θ,θ) (deriv τ θ,1) :=
      (((hX _ hq).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq θ
        (ht'.hasDerivAt.prodMk (hasDerivAt_id' _)) rfl).deriv
    obtain ⟨_,hi',hs',hy',_⟩ := ht θ h
    have hcore := band_moment_fan_core (θ := θ) hs hd hk hsel hp'
      ⟨hi'.1.le,hi'.2⟩ ⟨hy'.1.1,hy'.2⟩ hs'
    have hval : ψ (r (y θ) (v (τ θ,θ))) / ψ (s (y θ)) - 1 = ρ (τ θ,θ) := by
      unfold r
      rw [show s (y θ) = η (τ θ,θ) from hs',show fluxCoreWeight S P d k (y θ) =
        fluxRadiusCut (τ θ/l) from hcore]
    have hu' : (deriv τ θ,1) = deriv τ θ • ((1,0) : Q) + (0,1) := by ext <;> simp
    unfold g
    rw [hd',hval,hu',map_add,map_smul,inner_add_right,real_inner_smul_right]
    simp only [a,b,B,y,← tubeCrossL_apply,map_smul,real_inner_smul_left]
    ring
  rw [← intervalIntegral.integral_congr_ae_restrict heq]
  exact hl₁

end RemovableSingularityLean.Weights
