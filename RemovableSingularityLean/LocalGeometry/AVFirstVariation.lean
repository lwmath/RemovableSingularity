/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVTotal
public import RemovableSingularityLean.LocalGeometry.AVHorizontalFlow
import RemovableSingularityLean.RemovalCriteria.PlaneGlobalFlow

/-!
# Anisotropic first variation for a two-varifold

§2. Use the actual pushforward with tangential Jacobian.
Each relatively compact measurable window containing the support gives
the same derivative. No rectifiability, multiplicity or stationarity
condition is imposed on the measure.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle
open scoped Bundle Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {e : OpenPartialHomeomorph N E3}
  {X : (x : N) → TangentSpace I₃ x} {Φ : ℝ → N → N} {ε : ℝ}
open MeasureTheory
open scoped ENNReal
variable {μ : Measure (AVPlane N)} {F : (x : N) → PlaneAt x → ℝ}

open RemovalCriteria

/-- At every two-plane, for either normal and in every orthonormal frame,
the density is the horizontal derivative plus the contraction with B. -/
theorem av_density_frame (hG : elliptic_integrand G)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hk : IsCompact (closure {x | X x ≠ 0}))
    (x : N) (n : TangentSpace I₃ x) (hn : ‖n‖ = 1)
    (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I₃ x)) :
    avPlaneRate G X ⟨x,normalPlane x n hn⟩ =
      horizontal 0 (fun y v _ => G y v) x n (fun _ => X x) +
        ∑ i, ∑ j, (G x n * ⟪b i,b j⟫ - ⟪b i,n⟫ * fderiv ℝ (G x) n (b j)) *
          ⟪b i,avGradient X x (b j)⟫ := by
  obtain ⟨ε,Φ,hε,h₀,hf,_⟩ := plane_global_flow hX hk
  exact (av_rate_forget hG hX hε h₀ hf ⟨⟨x,n⟩,hn⟩).trans (av_rate_frame x n b)

/-- A compactly supported C¹ generator admits a flow realizing the first
variation formula simultaneously on every admissible window. The rate
also differentiates total energy whenever that energy is finite. -/
theorem av_first_variation [MeasurableSpace N] [BorelSpace N]
    (hG : elliptic_integrand G) (he : extends_plane_integrand G F)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hk : IsCompact (closure {x | X x ≠ 0}))
    (μ : Measure (AVPlane N)) [IsLocallyFiniteMeasure μ] :
    Integrable (avPlaneRate G X) μ ∧ ∃ (ε : ℝ) (Φ : ℝ → N → N),
      0 < ε ∧ Φ 0 = id ∧
      (∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε)) ∧
      (∀ t ∈ Ioo (-ε) ε, ContMDiff I₃ I₃ 1 (Φ t)) ∧
      (∀ W : Set N, MeasurableSet W → IsCompact (closure W) →
        closure {x | X x ≠ 0} ⊆ W →
        (∀ᶠ t in 𝓝 0, IntegrableOn (fun P : AVPlane N => F P.base P.plane)
          {P | P.base ∈ W} (avPush (Φ t) μ)) ∧
        HasDerivAt (fun t => ∫ P in {P : AVPlane N | P.base ∈ W},
          F P.base P.plane ∂avPush (Φ t) μ) (∫ P, avPlaneRate G X P ∂μ) 0) ∧
      (Integrable (fun P : AVPlane N => F P.base P.plane) μ →
        (∀ᶠ t in 𝓝 0, Integrable (fun P : AVPlane N => F P.base P.plane) (avPush (Φ t) μ)) ∧
        HasDerivAt (fun t => ∫ P, F P.base P.plane ∂avPush (Φ t) μ)
          (∫ P, avPlaneRate G X P ∂μ) 0) := by
  obtain ⟨ε,Φ,hε,h₀,hf,hc⟩ := plane_global_flow hX hk
  have ha := av_variation hG hX hk hε h₀ hf (av_compact_mass μ hk)
  refine ⟨ha.2.1,ε,Φ,hε,h₀,hf,hc,?_,?_⟩
  · intro W hW hw hs
    have hm : μ {P : AVPlane N | P.base ∈ W} < ⊤ :=
      lt_of_le_of_lt (measure_mono (fun P h => (show P.base ∈ closure W from subset_closure h))) (av_compact_mass μ hw)
    have h := av_window hG he hX hk hε h₀ hf hW hw hs hm
    exact ⟨h.1,h.2.2⟩
  · intro hi
    have h := av_total hG he hX hk hε h₀ hf hi
    exact ⟨h.1,h.2.2⟩

end RemovableSingularityLean.LocalGeometry
