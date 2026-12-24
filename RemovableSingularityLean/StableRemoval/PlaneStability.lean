/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import RemovableSingularityLean.Foundations.Flow

/-!
# Stability on an open subset via the second derivative of the plane energy

§1 and §2. Properness is required on the larger domain.
Each test window lies in the possibly smaller region of stability.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Bundle Set Filter Manifold MeasureTheory RemovalCriteria
open scoped Topology ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {F : (x : N) → PlaneAt x → ℝ}
  {S U V : Set N}

theorem stable_iff_plane_second_derivative
    (hg : elliptic_integrand G) (h : extends_plane_integrand G F)
    (hs : embedded_surface S) (hp : proper_in S U) (hvu : V ⊆ U) :
    stable G S V ↔
      ∀ (X : (x : N) → TangentSpace I₃ x)
        (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x))),
        ∀ W : Set N, IsOpen W → IsCompact (closure W) → closure W ⊆ V →
          closure {x | X x ≠ 0} ⊆ W →
          ∀ (ε : ℝ) (Φ : ℝ → N → N), 0 < ε →
            ∀ (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
              (hc : ∀ s ∈ Ioo (-ε) ε, ContMDiff I₃ I₃ 1 (Φ s)) (e : ℝ → ℝ),
              (∀ t, ∀ ht : t ∈ Ioo (-ε) ε,
                e t = ∫ y in Φ t '' S ∩ W, planeDensityC1 (hs.c1_flow_image hx h₀ hf hc ht) F y
                  ∂(surfaceMeasure N)) →
                (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ e t) ∧ DifferentiableAt ℝ (deriv e) 0 ∧
                  0 ≤ deriv (deriv e) 0 := by
  constructor
  · intro hv X hx W ho hk hw hsub ε Φ hε h₀ hf hc e he
    apply hv.second_derivative hg hx ho hk hw hsub hε h₀ hf
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
    rw [he t ht]
    exact (automatic_plane_window hg h hs hp hx ho hk (hw.trans hvu) hsub h₀ hf hc ht).2.2.2.2
  · intro hv X hx W ho hk hw hsub
    obtain ⟨ε, Φ, hε, h₀, hf, hc, e, he⟩ :=
      plane_flow_energy_exists hg h hs hp hx ho hk (hw.trans hvu) hsub
    obtain ⟨h₁,h₂,h₃⟩ := hv X hx W ho hk hw hsub ε Φ hε h₀ hf hc e (fun t ht => (he t ht).1)
    exact ⟨ε,Φ,e,hε,h₀,hf,fun t ht => (he t ht).2,deriv e,deriv (deriv e) 0,h₃,
      h₁.mono fun _ h' => h'.hasDerivAt,h₂.hasDerivAt⟩

end RemovableSingularityLean.StableRemoval
