/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnShift
public import RemovableSingularityLean.StableRemoval.FullTurnEndpointIntegral
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quantitative angular cancellation on a logarithmic band

§7. Use the actual graph chosen from the spherical flow.
The remaining input is the surface-area estimate for the log gradient
against a cutoff test. It is stated for the very same signed height
and the open domain of the projection. The good set includes points
where the test vanishes, and no projection there is required.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped Real RealInnerProductSpace ContDiff

local notation "μ" => radialMeasure
local notation "ν" => surfaceMeasure E3
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "U" => ball (0 : E3) 1
local notation "T" => (2 * π)

/-- For fixed l take α = √θ and τ = θ/σ. When the input energy E
and transport D are of order θ² and the masses m and J tend to
zero, the bound divided by θ can be made arbitrarily small by
letting σ tend to zero after θ. -/
theorem full_turn_angular {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → L ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S k : Set E3} {Φ : ℝ → E3 → E3} {N : E3 → E3}
      {f : E3 → ℝ} {β : E3 → Cov} {l b ε D E B m α τ : ℝ},
      embedded_surface S → proper_in S (U \ {0}) → stationary F S (U \ {0}) →
      IsCompact k → k ⊆ S → ContinuousOn f S →
      (∀ x ∈ S, f x ≠ 0 → x ∈ k ∧ ‖x‖ < 1/4) →
      ContinuousOn N S → (∀ x ∈ S, euclideanUnitNormal S x (N x)) →
      Continuous (Function.uncurry Φ) → Φ 0 = id →
      (∀ t, MeasurePreserving (Φ t) ((μ).restrict k) ((μ).restrict k)) →
      (∀ x ∈ k, ∀ t, Φ t x ∈ k ∧ ‖Φ t x‖ = ‖x‖ ∧
        HasDerivAt (fun s => Φ s x) (tubeCross (N (Φ t x)) (Φ t x)) t) →
      0 < l → b ∈ Ioc (0:ℝ) (1/65536) → 6*ε ≤ b*(l/2) → ε ≤ b →
      0 < α → 0 < τ → 0 ≤ B → ContinuousOn β (sphere 0 1) →
      (∀ n : E3, ‖n‖ = 1 → ‖β n‖ ≤ B) →
      (∀ n n' : E3, ‖n‖ = 1 → ‖n'‖ = 1 → ‖β n - β n'‖ ≤ B * ‖n - n'‖) →
      (∫ x in k, f x^2 ∂μ) ≤ 1 →
      (∫ x in k, f x^2 * (‖x‖ * gapBaseCurvature S x)^2 ∂μ) ≤ E →
      (∫ x in k, f x^2 * min 1 (fullTurnCost S Φ T x)^2 ∂μ) ≤ D →
      (∀ t ∈ Icc 0 T, (∫ x in k, (f (Φ t x) - f x)^2 ∂μ) ≤ D) →
      let G := fullTurnGood S k Φ T l ε
      let V := fun x => svShape S N x (tubeCross (N x) x)
      let A := fullTurnDomain S (Φ T) N (l/2) b
      let P := 2*(E + (l⁻¹)^2*D)
      let H := 2*C*(96/(l/2))*Real.sqrt (96/(l/2))
      (∫ x in k \ G, f x^2 ∂μ) ≤ m →
      ∃ a : E3 → ℝ, FullTurnSheet S (Φ T) N (l/2) b a ∧
        let w := fun p => a p • N p
        ∀ {φ : E3 → ℝ} {J : ℝ}, EqOn φ f G →
          IntegrableOn (fun x => φ x^2 * ‖gapLogGradient A w x‖^2) A ν →
          (∫ x in A, φ x^2 * ‖gapLogGradient A w x‖^2 ∂ν) ≤ J →
          |∫ x in k, f x^2 * β (N x) (V x) ∂μ| ≤
            B * (E + P + D + D) + B * (τ⁻¹*E + τ*(2*(m+D))) +
            B * (96*(D + P) + H*(α⁻¹*D + α^3) + 216*(τ⁻¹*D + τ*J)) / T := by
  obtain ⟨C,hC,hend⟩ := full_turn_endpoint hL hb hh hf hell
  refine ⟨C,hC,?_⟩
  intro S k Φ N f β l b ε D E B m α τ hs hp hstat hk hks hcf hsup hc hn hφ h0 hP hm
    hl hb' hε hε' hα hτ hB hβ hβ' hlip hmass hE hΔ hD G V A P H hbad
  have h₀ (x) (hx : x ∈ k) : x ≠ 0 := (hp.1 (hks hx)).2
  have := full_turn_finite_radial hs hk hks (fun h => h₀ _ h rfl)
  have hT : 0 < T := mul_pos zero_lt_two Real.pi_pos
  have he : ε ≤ 1 := by linarith only [hε',hb'.2]
  have hm' : ∀ t, MapsTo (Φ t) k k := fun t x hx => (hm x hx t).1
  have hY : Continuous (Φ T) := hφ.comp (continuous_const.prodMk continuous_id)
  have hf' := hcf.mono hks
  have hG := full_turn_good_measurable hs hp hk hks hφ hm' T l ε
  have hg : G ⊆ k := fun _ h => h.1
  have hA (x) (hx : x ∈ G) (hz : f x ≠ 0) : x ∈ A ∧
      dist x (Φ T x) ≤ 6*‖x‖*fullTurnCost S Φ T x ∧
      ‖N x - N (Φ T x)‖ ≤ fullTurnCost S Φ T x := by
    have hx' := hks (hg hx)
    refine full_turn_good_end hs hp hc hn hks hφ h0 hm hl hε hε' hx ?_ (hsup x hx' hz).2
    filter_upwards [self_mem_nhdsWithin,(hcf x hx').eventually_ne hz]
      with y hy hy' using (hsup y hy hy').1
  obtain ⟨a,ha⟩ := full_turn_sheet hs hp hc hn (half_pos hl) hb' (Φ T)
  refine ⟨a,ha,?_⟩
  intro w φ J heq hi hJ
  let Z := gapLogGradient A w
  let W := fun x => ‖x‖ * ‖Z x‖
  let K := fun x => ‖Φ T x‖ * gapBaseCurvature S (Φ T x)
  let Δ := fullTurnCost S Φ T
  have hpt (x) (hx : x ∈ G) (hz : f x ≠ 0) : 0 ≤ Δ x ∧
      ‖N (Φ T x)-N x‖ ≤ 96*Δ x*K x + H*Δ x*Real.sqrt (Δ x) + 216*Δ x*W x := by
    obtain ⟨hx',hd,hN⟩ := hA x hx hz
    have hpos : 0 ≤ Δ x := (norm_nonneg _).trans hN
    exact ⟨hpos,(hend hs hp hstat hc hn (half_pos hl) hb' hY ha hx'
      (hsup x (hks (hg hx)) hz).2 hpos hd).2.2⟩
  obtain ⟨hiW,hW⟩ := full_turn_log_integral hG (full_turn_domain_measurable hs)
    (fun x hx hz => (hA x hx hz).1) (fun x hx => h₀ _ (hg hx)) heq hi hJ
  obtain ⟨hgΔ,_,hgK,_⟩ := full_turn_good_transport hs hp hk hks hf' hφ hm' hP
    hl he hE hΔ hD hbad T (right_mem_Icc.mpr hT.le)
  have hK : ContinuousOn K k := hY.continuousOn.norm.mul
    (((continuousOn_gapBaseCurvature hs).mono hks).comp hY.continuousOn (hm' T))
  have hiK : IntegrableOn (fun x => f x^2*K x^2) G μ :=
    (full_turn_integrable hk ((hf'.pow 2).mul (hK.pow 2))).mono_set hg
  have hiΔ : IntegrableOn (fun x => f x^2*Δ x^2) G μ :=
    (full_turn_integrable hk ((hf'.pow 2).mul
      ((full_turn_cost_continuous hs hk hks hφ hm' T).pow 2))).mono_set hg
  have hiF : IntegrableOn (fun x => f x^2) k μ := full_turn_integrable hk (hf'.pow 2)
  have hgF : (∫ x in G, f x^2 ∂μ) ≤ 1 :=
    (setIntegral_mono_set hiF (Eventually.of_forall fun x => sq_nonneg (f x))
      (Eventually.of_forall fun _ h => hg h)).trans hmass
  have hH : 0 ≤ H := by unfold H; positivity
  have hbound := full_turn_endpoint_integral (A := fun x => β (N x)) hG hB
    (fun x hx => hβ' _ (hn _ (hks (hg hx))).1) hH hα hτ hpt (hiF.mono_set hg)
    hiΔ hiK hiW hgF hgΔ hgK hW
  have hshift := full_turn_angular_shift hs hp hk hks hf' hc hn hφ h0 hm' hP
    (fun x hx t => (hm x hx t).2.2) hT hl he hτ hB hβ hβ' hlip hE hΔ hD hbad
  let I := ∫ x in k, f x^2 * β (N x) (V x) ∂μ
  let R := ∫ x in G, f x^2 * β (N x) (N (Φ T x) - N x) ∂μ
  have h := abs_sub_le I (R/T) 0
  rw [sub_zero,sub_zero,abs_div,abs_of_pos hT] at h
  exact h.trans (add_le_add hshift (div_le_div_of_nonneg_right hbound hT.le))

end RemovableSingularityLean.StableRemoval
