/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialMomentBounds
public import RemovableSingularityLean.Weights.InitialReal
public import RemovableSingularityLean.OneSidedCurvature.MassAnnulusPunctured
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith

/-!
# The initial inverse moment

§6. Apply the annular estimate to the actual dimensionless
curvature radius on the original punctured surface. The exponent and
constant precede the choice of surface, smoothing and padding. Use one
sequence for the normalization, the gradient and both moment bounds.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

open Metric
local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff
local notation "B" => ball (0 : E3) 1

theorem initial_moment {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ η₀ C : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ 0 < C ∧ ∀ {S : Set E3} {α : ℝ},
    embedded_surface S → proper_in S P₀ → stationary F S P₀ → stable F S P₀ →
    IsBoundedUnder (· ≤ ·) atTop (dyadicRate (growthArea S)) →
    limsup (dyadicRate (growthArea S)) atTop = α → 0 < α → α < 1 →
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (dyadicRate (growthArea S) ∘ j) atTop (𝓝 α) ∧
      ∀ ε ∈ Ioc (0:ℝ) 1, ∀ b : ℝ, ∀ γ : ℝ, 0 < γ → ∀ᶠ i in atTop,
        let M := initialScale (j i)
        let W := initialWeight S α ε M
        let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η₀))
        0 < initialMass S α ε M ∧
        exp (-γ * M) ≤ (initialMass S α ε M)⁻¹ ∧
        (initialMass S α ε M)⁻¹ ≤ exp (γ * M) ∧
        IntegrableOn W (S ∩ initialBand M 0) radialMeasure ∧
        (∫ x in S ∩ initialBand M 0, W x ∂radialMeasure) = 1 ∧
        (∀ x ∈ S, 0 < W x ∧
          ‖‖x‖ • gapBaseGradient S (fun y => log (W y)) x -
            α • (‖x‖ • gapBaseGradient S (fun y => log ‖y‖) x)‖ ≤ ε) ∧
        IntegrableOn g (S ∩ initialBand M b) radialMeasure ∧
        (∫ x in S ∩ initialBand M b, g x ∂radialMeasure) ≤ C ∧
        ∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M b →
          (∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
          (∫ x in S ∩ A, g x ∂radialMeasure) ≤ C * exp (-ε * M / 5) := by
  obtain ⟨η,hη,hη',h⟩ := mass_annulus_punctured hl hb hh hf hell
  obtain ⟨L,ρ,_,hρ,hann⟩ := h (η/2) ⟨half_pos hη,half_lt_self hη⟩
  let K := E (exp 10) * E L * E (exp 10) * 4
  let D := K * 2 + K * E (exp 4)
  have hD : D ≠ ⊤ := by unfold D K; finiteness
  have hd : D ≤ E (D.toReal + 1) :=
    (ENNReal.ofReal_toReal hD).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨η/2,D.toReal + 1,half_pos hη,(half_lt_self hη).trans_le hη',by positivity,?_⟩
  intro S α hs hp hstat hstable hub ha hα hα'
  let f := fun x => E (relativeCurvatureRadius S x ^ (-(2 + η/2)))
  have hring (k : ℕ) (hk : growthRadius k / 2 ≤ ρ) :
      (∫⁻ x in S ∩ growthAnnulus k, f x ∂μ) ≤ E L * μ (S ∩ initialWide k) := by
    refine le_trans ?_ (hann hs hp hstat hstable (half_pos (exp_pos _)) hk).1
    refine lintegral_mono_set (inter_subset_inter_right _ ?_)
    exact fun _ hx => ⟨hx.1.le,by rw [mul_div_cancel₀ _ two_ne_zero]; exact hx.2⟩
  obtain ⟨j,hj,ht,hinit⟩ := initial_density hs hp hub ha hα hα'
  refine ⟨j,hj,ht,?_⟩
  intro ε he b γ hg
  have hm := initial_scale_top.comp hj.tendsto_atTop
  filter_upwards [hinit ε he.1 (b+4) γ hg, hm.eventually (initial_small hρ b),
    hm.eventually (eventually_ge_atTop 0)] with i hi hsmall hM
  intro M W g
  obtain ⟨hpos,hlo,hup,hiw,hw,hgrad,htail⟩ := hi
  have hmass := initial_padded hs he.1.le hM hpos hw hiw
    (b := b+4) (fun A hA hsub => ⟨(htail A hA hsub).1,(htail A hA hsub).2.1⟩)
  obtain ⟨hall,hend⟩ := initial_moment_bounds hs ⟨hα.le,hα'.le⟩ ⟨he.1.le,he.2⟩ f hsmall hring
    hpos hmass (fun A hA hsub => ⟨(htail A hA hsub).1,(htail A hA hsub).2.2⟩)
  have hC : 0 ≤ D.toReal + 1 := by positivity
  obtain ⟨hi',h'⟩ := initial_real hs hp (initial_band_measurable M b) hpos hC
    (p := -(2 + η/2)) (hall.trans (le_self_add.trans hd))
  refine ⟨hpos,hlo,hup,hiw,hw,hgrad,hi',h',?_⟩
  intro A hA hsub hfar
  have H := (hend A hA hsub hfar).trans (mul_le_mul_left (le_add_self.trans hd) _)
  rw [← ENNReal.ofReal_mul hC] at H
  exact (initial_real hs hp hA hpos (mul_nonneg hC (exp_pos _).le) (p := -(2 + η/2)) H).2

end RemovableSingularityLean.Weights
