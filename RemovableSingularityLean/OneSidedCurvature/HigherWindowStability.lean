/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherWindowShape
public import RemovableSingularityLean.LocalGeometry.SVLocalize
import RemovableSingularityLean.OneSidedCurvature.HigherWindowVariation
import RemovableSingularityLean.LocalGeometry.SVSurfaceIBP
import RemovableSingularityLean.LocalGeometry.SVCover
import RemovableSingularityLean.LocalGeometry.SVLimit
import RemovableSingularityLean.LocalGeometry.SVApprox
import RemovableSingularityLean.LocalGeometry.SVContinuity
import RemovableSingularityLean.LocalGeometry.JOCoercive

/-!
# Stability on an oriented window with arbitrary stationary region

§2. Apply the surface integration by parts and the normal
speed approximation for local variations to the local flows. Each approximant is
one ambient velocity, so the second variation retains all cross terms.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "D" => fderiv ℝ
variable {S W U : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}
variable {f : E3 → Fin 2 → E3} {u : E3 → ℝ}
variable {l L : ℝ} {Y : E3 → E3}
local notation "Ω" => ball (0 : E3) 1
local notation "μ" => surfaceMeasure E3
local notation "M₀" => (S ⊓ W)
local notation "a" => svShape M₀ N
local notation "σ" => (fun y => ∑ i, ‖a y (f y i)‖ ^ 2)
local notation "Q₀" => (fun y => svQuadratic F M₀ N f (y,svJet M₀ N u y))
open scoped Manifold
local notation "g₀" => (fun y => gapTangentialGradient M₀ (N y) u y)
local notation "B₁" => (fun y => σ y * u y ^ 2)
local notation "B₂" => (fun y => ‖g₀ y‖ ^ 2 + u y ^ 2)

private theorem higher_window_orientation (hs : embedded_surface S) (hm : MeasurableSet M₀)
    (hN : ContinuousOn N M₀) (hn : ∀ y ∈ M₀, euclideanUnitNormal S y (N y)) :
    ∃ ν : E3 → E3, Measurable ν ∧ (∀ y ∈ S, euclideanUnitNormal S y (ν y)) ∧ EqOn ν N M₀ := by
  classical
  obtain ⟨m, hm', _, hv⟩ := exists_measurable_unit_normal hs
  let ν := (S ∩ W).piecewise ((S ∩ W).piecewise N (fun _ => 0)) m
  have he : EqOn ν N M₀ := by
    intro y hy
    simp only [ν, piecewise_eq_of_mem _ _ _ hy]
  refine ⟨ν, (hN.measurable_piecewise (g := fun _ => 0) continuousOn_const hm).piecewise
    hm hm', ?_, he⟩
  intro y hy
  by_cases h : y ∈ M₀
  · rw [he h]
    exact hn _ h
  · rw [show ν y = m y from piecewise_eq_of_notMem _ _ _ h]
    exact hv _ hy

private theorem higher_window_nonneg
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S U) (hU : U ⊆ Ω)
    (ho : IsOpen W) (hkW : IsCompact (closure W)) (hw : closure W ⊆ U)
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (hdata : ∀ y ∈ M₀, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0)
    (hstable : stable F S U)
    (hu : ContDiff ℝ 1 u) (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W)
    (he : ∀ y ∈ M₀, Y y = u y • N y)
    {k : Set E3} (hk : IsCompact k) (hkm : k ⊆ M₀) (hku : ∀ y ∈ M₀, u y ≠ 0 → y ∈ k) :
    0 ≤ ∫ y in M₀, Q₀ y ∂μ := by
  obtain ⟨δ, Φ, E, hδ, h₀, hΦ, hE, d, b', ha, hd, hd'⟩ :=
    hstable Y (contMDiff_vectorSpace_iff_contDiff.mpr hY) W ho hkW hw hsub
  obtain ⟨hm,hμ⟩ := higher_window_measure hl hb hstat hU ho hkW hw
  obtain ⟨ν,hν,hv,hν'⟩ := higher_window_orientation hs hm hN hn
  obtain ⟨hi,D',hD,hD'⟩ := higher_window_secondVariation hl hb hh
    (fun y hy z hz => (hg y hy z hz).of_le (by decide)) hs hstat hU hν hv ho hkW hw
    hY hsub hδ h₀ hΦ hE
  have heq : EqOn (fun y => secondVariationDensity F Y y (ν y))
      (fun y => secondVariationDensity F Y y (N y)) M₀ := by
    intro y hy
    simp only [hν' hy]
  have hpos (y) (hy : y ∈ M₀) := hU (hw (subset_closure hy.2))
  have hi' := hi.congr_fun heq hm
  have h := sv_surface_ibp hm (fun y hy => hg _ (hpos y hy) _
      (norm_ne_zero_iff.mp ((hn y hy).1.trans_ne one_ne_zero)))
    (fun y hy => (isOpen_ball.eventually_mem (hpos y hy)).mono fun _ hz => hh _ hz)
    hdata hu hY he (sv_cover hs ho hN hn) hN hμ hk hkm hku hi'
  rw [setIntegral_congr_fun hm heq, h] at hD'
  have heqd : D' =ᶠ[𝓝 0] d := by
    filter_upwards [hd, hD] with _ ht ht' using ht'.unique ht
  rwa [hD'.unique (hd'.congr_of_eventuallyEq heqd)]

/-- The full anisotropic form for a compactly supported Lipschitz speed.
The comparison with the projected normal components uses this form
before replacing it by a scalar coercivity bound. -/
theorem higher_window_lipschitz
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S U) (hU : U ⊆ Ω)
    (ho : IsOpen W) (hkW : IsCompact (closure W)) (hw : closure W ⊆ U)
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (hdata : ∀ y ∈ M₀, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0)
    (hstable : stable F S U)
    (hu : HasCompactSupport ((S ∩ W).domRestrict u)) (hLip : ∃ C, LipschitzOnWith C u M₀) :
    IntegrableOn Q₀ M₀ μ ∧ 0 ≤ (∫ y in M₀, Q₀ y ∂μ) ∧
    IntegrableOn B₁ M₀ μ ∧ IntegrableOn B₂ M₀ μ := by
  obtain ⟨hm,hμ⟩ := higher_window_measure hl hb hstat hU ho hkW hw
  have hcov := sv_cover hs ho hN hn
  have hreg (y) (hy : y ∈ M₀) := hg y (hU (hw (subset_closure hy.2))) _
    (norm_ne_zero_iff.mp ((hn y hy).1.trans_ne one_ne_zero))
  obtain ⟨v,Y,k,C,hk,hkm,hv,ht⟩ := sv_approx hm ho inter_subset_right hcov hu hLip
  have hvc n := sv_smooth_continuous hcov hN (hv n).1
  have hb' n := (hv n).2.2.2.2.2
  have hs' n := (hv n).2.2.2.2.1
  have hlim := sv_limit hm hμ (sv_quadratic_continuous hcov hreg hdata)
    (by intro y _; simp [svQuadratic]) hk hkm hvc hb' hs' ht
  refine ⟨hlim.1, ?_, ?_⟩
  · apply ge_of_tendsto hlim.2
    exact Eventually.of_forall fun n => higher_window_nonneg hl hb hh hg hs hstat hU ho hkW hw hN hn
      hdata hstable (hv n).1 (hv n).2.1 (hv n).2.2.1 (hv n).2.2.2.1 hk hkm (hs' n)
  · have hσ := (sv_continuity hcov hreg hdata).2.2
    let T := M₀ ×ˢ (univ : Set (ℝ × E3))
    have hp : MapsTo Prod.fst T M₀ := fun _ hz => hz.1
    have hc : ContinuousOn (fun z : E3 × (ℝ × E3) => z.2.1) T :=
      continuous_snd.fst.continuousOn
    have hd : ContinuousOn (fun z : E3 × (ℝ × E3) => z.2.2) T :=
      continuous_snd.snd.continuousOn
    exact ⟨(sv_limit hm hμ ((hσ.comp continuousOn_fst hp).mul (hc.pow 2))
      (by intro y _; simp) hk hkm hvc hb' hs' ht).1,
      (sv_limit hm hμ ((hd.norm.pow 2).add (hc.pow 2))
        (by intro y _; simp) hk hkm hvc hb' hs' ht).1⟩

/-- The window, the frame and the covering number do not enter the constant.
The test need only have compact support relative to the window. -/
theorem higher_window_stability
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w)
    (hs : embedded_surface S) (hsub : S ⊆ U) (hoU : IsOpen U) (hU : U ⊆ Ω)
    (hstat : stationary F S U) (hstable : stable F S U)
    (ho : IsOpen W) (hkW : IsCompact (closure W)) (hw : closure W ⊆ U)
    (hN : ContinuousOn N M₀) (hn : ∀ y ∈ M₀, euclideanUnitNormal S y (N y))
    (hL : 0 ≤ L)
    (h₂ : ∀ y ∈ M₀, ‖D (D (Function.uncurry F)) (y,N y)‖ ≤ L)
    (h₃ : ∀ y ∈ M₀, ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,N y)‖ ≤ L)
    (φ : E3 → ℝ) (hu : HasCompactSupport ((S ∩ W).domRestrict φ))
    (hLip : ∃ C, LipschitzOnWith C φ M₀) :
    (∫ y in M₀, gapBaseCurvature S y ^ 2 * φ y ^ 2 ∂μ) ≤
      ((L ^ 2 / l + 3 * L) / (l / 2)) * (∫ y in M₀, ‖gapBaseGradient S φ y‖ ^ 2 + φ y ^ 2 ∂μ) := by
  obtain ⟨hm,_⟩ := higher_window_measure hl hb hstat hU ho hkW hw
  have hpos (y) (hy : y ∈ M₀) := hU (hw (subset_closure hy.2))
  have hreg (y) (hy : y ∈ M₀) := hg y (hpos y hy) _
    (norm_ne_zero_iff.mp ((hn y hy).1.trans_ne one_ne_zero))
  obtain ⟨f,hdata,hcurv⟩ := higher_window_fields hl hb hh hg hs
    (massStationary.of_open hoU hsub hstat) ho (subset_closure.trans (hw.trans hU)) hN hn
  obtain ⟨hQ,hpos',hW,hE⟩ := higher_window_lipschitz hl hb hh hg hs hstat hU ho hkW hw hN hn
    hdata hstable hu hLip
  have ha := ae_restrict_mem («μ» := μ) hm
  have hest := jo_coercive_of_form (X := id) (N := N) (F := F)
    (e := f) (A := fun y i => a y (f y i)) hl hL
    (ha.mono fun y hy => hreg y hy) (ha.mono fun y hy => h₂ y hy)
    (ha.mono fun y hy => h₃ y hy)
    (ha.mono fun y hy => hell y (hpos y hy) _ (hn y hy).1)
    (ha.mono fun y hy => (hdata y hy).1) (ha.mono fun y hy => (hdata y hy).2.2.2.1)
    (ha.mono fun y hy i => by
      obtain ⟨_,hsym,hz,_⟩ := hdata y hy
      rw [← hsym,hz,inner_zero_left])
    φ (fun y => gapTangentialGradient M₀ (N y) φ y) hQ hW hE hpos'
  refine le_trans (le_of_eq ?_) (hest.trans (le_of_eq (congrArg
    (fun z : ℝ => ((L ^ 2 / l + 3 * L) / (l / 2)) * z) ?_)))
  · exact setIntegral_congr_fun hm fun y hy => by rw [hcurv y hy]
  · exact setIntegral_congr_fun hm fun y hy => by rw [higher_window_gradient hs ho hy (hn y hy)]

end RemovableSingularityLean.OneSidedCurvature
