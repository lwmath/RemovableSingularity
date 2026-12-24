/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapVariation
public import RemovableSingularityLean.Foundations.Variation

/-!
# Endpoint equation from a localized ambient variation

§2. The missing geometric input in a patch is a compactly supported
ambient extension realizing the given height variation, together with the
area change formula for its flow. The energy comparison concerns values
at small times. It does not presume a derivative of either energy.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set MeasureTheory Filter Bundle
open scoped ContDiff Bundle Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : E → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  {R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x} {L : ∀ x, ℝ × T x → ℝ}
  {w : ∀ x, ℝ × T x} {ψ : E → ℝ} {s k : Set E}
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {δ : ℝ}

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E₃)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E₃ N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {S V W : Set N}
  {X : (x : N) → TangentSpace I₃ x}

/-- Use stationarity on the actual field and localization. For any witnesses
chosen by stationarity, the geometric change-of-variables identity transfers
the energy difference to the base. This works at either endpoint jet. -/
theorem gapEulerIntegrand_of_stationary
    (hstat : stationary G S V)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => Bundle.TotalSpace.mk' E₃ x (X x)))
    (ho : IsOpen W) (hcompact : IsCompact (closure W)) (hV : closure W ⊆ V)
    (hXW : closure {x | X x ≠ 0} ⊆ W)
    (hs : IsOpen s) (hk : IsCompact k) (hks : k ⊆ s) (hμ : μ k ≠ ⊤)
    (hsupp : ∀ x ∈ s \ k, gapTestJet R ψ x = 0)
    (hδ : 0 < δ)
    (hd : ∀ x ∈ k, ∀ t ∈ Icc (-δ) δ,
      DifferentiableAt ℝ (L x) (w x + t • gapTestJet R ψ x))
    (hval : ∀ t ∈ Icc (-δ) δ,
      ContinuousOn (fun x => L x (w x + t • gapTestJet R ψ x) - L x (w x)) k)
    (hder : ContinuousOn (fun p : ℝ × E =>
      fderiv ℝ (L p.2) (w p.2 + p.1 • gapTestJet R ψ p.2) (gapTestJet R ψ p.2))
      (Icc (-δ) δ ×ˢ k))
    (harea : ∀ (r : ℝ) (Φ : ℝ → N → N) (e : ℝ → ℝ), 0 < r → Φ 0 = id →
      (∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-r) r)) →
      (∀ t ∈ Ioo (-r) r, has_energy G (Φ t '' S) W (e t)) →
      ∀ᶠ t in 𝓝 (0 : ℝ), e t - e 0 =
        ∫ x in k, L x (w x + t • gapTestJet R ψ x) - L x (w x) ∂μ) :
    IntegrableOn (gapEulerIntegrand R L w ψ) s μ ∧
    (∫ x in s, gapEulerIntegrand R L w ψ x ∂μ) = 0 := by
  obtain ⟨r, Φ, e, hr, h0, hflow, he, hd0⟩ := hstat X hX W ho hcompact hV hXW
  obtain ⟨hi, hv⟩ := gap_hasDerivAt_integral hs hk hks hμ hsupp hδ hd hval hder
  have heq := harea r Φ e hr h0 hflow he
  exact ⟨hi, (hv.congr_of_eventuallyEq heq).unique (hd0.sub_const (e 0))⟩

end RemovableSingularityLean.LocalGeometry
