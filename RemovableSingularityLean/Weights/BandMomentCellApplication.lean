/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellTotal
public import RemovableSingularityLean.Weights.BandMomentCellIntegrable
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The discontinuous test with the extended radial field

§7. Use the actual divergence on the counting domain,
then replace the field in the weighted pairings and the jump. Finite
trace is required only for the last inequality.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3
local notation "U" => ball (0:E3) 1

theorem band_moment_cell_application {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {H d k : ℝ}, d ∈ Ioc (0:ℝ) r₀ → 0 < k →
    ∀ (N : Finset ℕ) (c : ℕ → E3) (τ : ℕ → ℝ)
      (S V K P W D : ℕ → Set E3) (R : ℕ → E3 → ℝ × ℝ → E3 × E3)
      (T₀ : ℕ → E3 → ℝ → ℝ) (χ w A q u r₁ : ℕ → E3 → ℝ)
      (Y : ℕ → E3 → E3) (D₀ : ℕ → E3 → ℝ),
    (∀ n ∈ N, ‖c n‖ + |τ n| / 2 ≤ 1 / 2) →
    (∀ n ∈ N, embedded_surface (S n)) → (∀ n ∈ N, proper_in (S n) (W n)) →
    (∀ n ∈ N, IsOpen (W n)) →
    (∀ n ∈ N, stationary (N := E3) (fun x => F (c n + τ n • x)) (S n) (W n)) →
    (∀ n ∈ N, K n ⊆ ball (0:E3) (1/4)) → (∀ n ∈ N, S n ∩ V n ⊆ K n) →
    (∀ n ∈ N, FluxTurnSelection (S n) (V n) (K n) H d k (P n) (R n) (T₀ n)) →
    (∀ n ∈ N, ∃ ν : E3 → E3, ContinuousOn ν (S n) ∧ ∀ x ∈ S n, euclideanUnitNormal (S n) x (ν x)) →
    (∀ n ∈ N, ∀ x ∈ S n, 0 < ‖x‖) →
    (∀ n ∈ N, D n ⊆ S n) → (∀ n ∈ N, MeasurableSet (D n)) →
    (∀ n ∈ N, ∀ x ∈ D n, D n ∈ 𝓝[S n] x) →
    (∀ n ∈ N, LocallyLipschitzOn (S n) (χ n)) → (∀ n ∈ N, LocallyLipschitzOn (S n) (w n)) →
    (∀ n ∈ N, ∀ x ∈ S n, χ n x ≠ 0 → 0 < w n x) →
    let I := fun n (x : E3) => F (c n + τ n • x)
    let Y₀ := fun n x => fluxIntrinsicTensor (I n) (S n) x (Y n x)
    let F₁ := fun n x => svAreaFactor • Y₀ n x
    (∀ n ∈ N, ContinuousOn (F₁ n) (D n)) →
    (∀ n ∈ N, ∀ ψ : E3 → ℝ, (∃ L, LipschitzOnWith L ψ (D n)) →
      HasCompactSupport ((D n).domRestrict ψ) →
      let a := fun x => ψ x * (-D₀ n x)
      let b := fun x => ⟪Y₀ n x,gapBaseGradient (S n) ψ x⟫
      IntegrableOn a (D n) μ ∧ IntegrableOn b (D n) μ ∧
        (∫ x in D n, a x ∂μ) = (∫ x in D n, b x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict (D n), DifferentiableWithinAt ℝ ψ (S n) x) →
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → ∀ η t θ : ℝ,
    let s := fun n => fluxRadius (S n) (P n) d k
    let r := fun n => fluxAdjustedRadius (I n) (S n) (P n) d k
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t
    let ρ := fun n x => ψ (r n x) / ψ (s n x)
    let ν := fun n x => gapBaseNormal (S n) x x
    let T := fun n x => joP (I n) (x,ν n x)
    let G := fun n => gapBaseGradient (S n) (fun y => log (r n y))
    let Z := fun n x => ‖x‖⁻¹ • bandZ (S n) (w n) θ x
    let f := fun n x => χ n x * √(w n x * ψ (s n x))
    let H₀ := fun n x => (2*√(w n x * ψ (s n x))) • gapBaseGradient (S n) (χ n) x +
      (θ*f n x) • (‖x‖⁻¹ • bandR (S n) x)
    let U₁ := fun n x => ρ n x*(f n x^2*A n x + f n x^2*(q n x+u n x+r₁ n x))
    let pairing := fun (Y : ℕ → E3 → E3) n x => ρ n x*(f n x^2*T n x (Y n x) (Z n x - b (r n x) • G n x) +
      f n x*T n x (Y n x) (H₀ n x))
    let total := fun g : ℕ → E3 → ℝ => ∑ n ∈ N, ∫ x in S n, g n x ∂μ
    let centres := fun n => fluxContributing (S n) (P n) (V n) d k
    let J := fun n => fluxTraceSum (centres n) (R n) (T₀ n)
      (fun x => f n x^2 * ‖F₁ n x‖ * bandMomentJump (I n) (S n) (P n) d k ψ x)
    (∀ n ∈ N, LocallyLipschitzOn (S n) (f n)) →
    (∀ n ∈ N, ∀ x ∈ S n, f n x ≠ 0 → closedBall x (30*d) ⊆ V n) →
    (∀ n ∈ N, ∀ x ∈ S n, x ∉ D n → f n =ᶠ[𝓝[S n] x] fun _ => 0) →
    (∀ n ∈ N, ∀ᵐ x ∂(μ).restrict (S n), f n x ≠ 0 →
      DifferentiableWithinAt ℝ (fun y => log (r n y)) (S n) x) →
    (∀ n ∈ N, ∀ᵐ x ∂(μ).restrict (S n), f n x ≠ 0 → -D₀ n x = A n x + q n x + u n x + r₁ n x) →
    Monotone φ → (∀ z, z ≤ -1 → φ z = 0) → (∀ z, 0 ≤ z → φ z = 1) → 0 < η →
    ∀ {L : ℝ}, 0 < L →
    (∀ n ∈ N, ∀ x ∈ S n ∩ V n, 0 < r n x ∧ s n x / L ≤ r n x ∧ r n x ≤ s n x * L) →
    (∀ n ∈ N, ContinuousOn (Z n) {x ∈ S n | f n x ≠ 0}) →
    (∀ n ∈ N, ∀ x ∈ D n, (∀ v, 0 ≤ T n x v v) ∧
      (∀ v, T n x v (Y n x) = T n x (Y n x) v) ∧ T n x (Y n x) (Y n x) ≤ A n x) →
    let X := fun n x => b (s n x) • G n x
    let D₁ := fun n x => b (s n x) • fluxIntrinsicTensor (I n) (S n) x (G n x)
    let X₀ := fun n x => f n x^2 * ⟪D₁ n x,X n x⟫
    let Yp := fun n x => f n x^2 * ⟪D₁ n x,Z n x⟫
    let Zp := fun n x => f n x^2 * ⟪fluxIntrinsicTensor (I n) (S n) x (Z n x),Z n x⟫
    let H₁ := fun n x => if f n x = 0 then 0 else T n x (H₀ n x) (H₀ n x)
    (∀ n ∈ N, IntegrableOn (fun x => f n x^2 * A n x) (S n) μ ∧
      IntegrableOn (X₀ n) (S n) μ ∧ IntegrableOn (Yp n) (S n) μ ∧
      IntegrableOn (Zp n) (S n) μ ∧ IntegrableOn (H₁ n) (S n) μ) →
    ∀ Y' : ℕ → E3 → E3,
    (∀ n ∈ N, EqOn (Y' n) (Y n) (closure {x ∈ S n | f n x ≠ 0})) →
    let F' := fun n x => svAreaFactor • fluxIntrinsicTensor (I n) (S n) x (Y' n x)
    let J' := fun n => fluxTraceSum (centres n) (R n) (T₀ n)
      (fun x => f n x^2 * ‖F' n x‖ * bandMomentJump (I n) (S n) (P n) d k ψ x)
    let W' := pairing Y'
    let V' := fun n x => f n x^2*T n x (Y' n x) (Z n x - X n x)
    (∀ n ∈ N, J' n = J n) →
    (∀ n ∈ N, IntegrableOn (fun x => f n x^2*T n x (X n x) (X n x)) (S n) μ ∧
      IntegrableOn (fun x => f n x^2*T n x (Z n x) (Z n x)) (S n) μ ∧
      IntegrableOn (fun x => f n x^2*T n x (X n x) (Z n x)) (S n) μ ∧
      IntegrableOn (U₁ n) (S n) μ ∧ IntegrableOn (W' n) (S n) μ ∧ IntegrableOn (V' n) (S n) μ) ∧
    ((∀ n ∈ N, J' n < ⊤) → total U₁ ≤ total W' + (∑ n ∈ N, (J' n).toReal)) := by
  obtain ⟨r₀,hr₀,hcell⟩ := band_moment_cell_total hl hb hh hF hell
  refine ⟨r₀,hr₀,?_⟩
  intro H d k hd hk N c τ S V K P W D R T₀ χ w A q u r₁ Y D₀ hscale hs hp ho hstat hK hSV hsel
    hn hpos hD hm hrel hχ hw hW I Y₀ F₁ hy hweak φ hφ η t θ s r ψ b ρ ν T G Z f H₀ U₁ pairing
    total centres J hf hbuf hz hr hdiv hmon hl₀ hr₀' hη L hL hbound hZ hT X D₁ X₀ Yp Zp H₁ hi
    Y' he F' J' W' V' hJ
  let W₁ := pairing Y
  have hint (n) (hn' : n ∈ N) := by
    obtain ⟨_,hh',hF',hell'⟩ := flux_scale_inputs hb hh hF hell (hscale n hn')
    obtain ⟨ha,hx,hz',hp',hh₀⟩ := hi n hn'
    exact band_moment_cell_integrable hl hh' hF' hell' (hs n hn') hd.1 hk (hK n hn')
      (hsel n hn') hφ hmon hl₀ hr₀' hη t θ (Y := Y n) (D₀ := D₀ n) (A₀ := A n)
      (q := q n) (u := u n) (r₁ := r₁ n) hL (hpos n hn') (hD n hn') (hm n hn')
      (hχ n hn') (hw n hn') (hW n hn') (hbound n hn') (hf n hn') (hbuf n hn')
      (hz n hn') (hZ n hn') (hy n hn') (hweak n hn') (hT n hn') (hr n hn')
      (hdiv n hn') ha hx hz' hp' hh₀
  have heW (n) (hn' : n ∈ N) : W₁ n =ᵐ[(μ).restrict (S n)] W' n := by
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface (hs n hn'))] with x hx
    by_cases h : f n x = 0
    · simp [W₁,W',pairing,h]
    unfold W₁ W' pairing
    rw [he n hn' (subset_closure ⟨hx,h⟩)]
  constructor
  · intro n hn'
    obtain ⟨hx,hz',hp',hu,hw',hv⟩ := hint n hn'
    refine ⟨hx,hz',hp',hu,hw'.congr (heW n hn'),hv.congr ?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface (hs n hn'))] with x hx'
    change f n x^2*T n x (Y n x) (Z n x - X n x) = V' n x
    by_cases h : f n x = 0
    · simp [V',h]
    unfold V'
    rw [he n hn' (subset_closure ⟨hx',h⟩)]
  intro hfin
  have he₁ : total W' = total W₁ := Finset.sum_congr rfl fun n hn' =>
    integral_congr_ae (heW n hn').symm
  have he₂ : (∑ n ∈ N, (J' n).toReal) = ∑ n ∈ N, (J n).toReal :=
    Finset.sum_congr rfl fun n hn' => congrArg ENNReal.toReal (hJ n hn')
  rw [he₁,he₂]
  refine hcell hd hk N c τ S V K P W D R T₀ χ w A q u r₁ Y D₀ hscale hs hp ho hstat hK
    hSV hsel hn hpos hD hm hrel hχ hw hW hy hweak hφ η t θ hf hbuf hz hr hdiv ?_ ?_
  · intro n hn'
    obtain ⟨_,_,_,hu,hw',_⟩ := hint n hn'
    exact ⟨hu,hw'⟩
  intro n hn'
  exact (hJ n hn').symm.trans_lt (hfin n hn')

end RemovableSingularityLean.Weights
