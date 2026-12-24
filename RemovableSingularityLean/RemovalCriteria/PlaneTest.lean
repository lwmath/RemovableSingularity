/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.PlaneVariation
public import RemovableSingularityLean.RemovalCriteria.PlaneGlobalFlow

/-!
# The plane energy test on the manifold

§1. Each compactly supported C¹ field admits a
spatially C¹ flow on one time interval for all initial points. Testing
the plane integral for every such realization is equivalent to the
variation predicate used in the two extension statements.
-/

public section

open Bundle Set Filter MeasureTheory
open scoped Bundle ContDiff Manifold Topology

namespace RemovableSingularityLean.RemovalCriteria

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {F : (x : N) → PlaneAt x → ℝ}
  {S V : Set N}

/-- The function tested for first or second variation is the actual
plane energy near zero. The same open window is used for every time. -/
@[expose] def plane_variation_test (F : (x : N) → PlaneAt x → ℝ)
    (hs : embedded_surface S) (V : Set N) (test : (ℝ → ℝ) → Prop) : Prop :=
  ∀ (X : (x : N) → TangentSpace I₃ x)
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x))),
    ∀ W : Set N, IsOpen W → IsCompact (closure W) → closure W ⊆ V →
      closure {x | X x ≠ 0} ⊆ W →
      ∀ (ε : ℝ) (Φ : ℝ → N → N), 0 < ε →
        ∀ (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
          (hc : ∀ t ∈ Ioo (-ε) ε, ContMDiff I₃ I₃ 1 (Φ t)),
        ∃ (δ : ℝ) (e : ℝ → ℝ), 0 < δ ∧ δ ≤ ε ∧ test e ∧
          ∀ t, ∀ ht : t ∈ Ioo (-ε) ε, t ∈ Ioo (-δ) δ →
            let d := planeDensityC1 (hs.c1_flow_image hx h₀ hf hc ht) F
            MeasurableSet (Φ t '' S ∩ W) ∧ IntegrableOn d (Φ t '' S ∩ W) (surfaceMeasure N) ∧
              e t = ∫ y in Φ t '' S ∩ W, d y ∂(surfaceMeasure N)

theorem plane_variation_iff (h : extends_plane_integrand G F)
    (hs : embedded_surface S) (test : (ℝ → ℝ) → Prop) :
    variation_test G S V test ↔ plane_variation_test F hs V test := by
  constructor
  · intro hv X hx W ho hk hw hsub ε Φ hε h₀ hf hc
    obtain ⟨r,Ψ,e,hr,hψ,hg,he,htest⟩ := hv X hx W ho hk hw hsub
    refine ⟨min ε r,e,lt_min hε hr,min_le_left _ _,htest,?_⟩
    intro t ht ht'
    apply (h.has_energy_iff_flow hs hx h₀ hf hc ht).mp
    rw [variation_flow_eq hx hε hr h₀ hψ hf hg ht']
    exact he _ (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) ht')
  · intro hv X hx W ho hk hw hsub
    have hcpt := hk.of_isClosed_subset isClosed_closure (hsub.trans subset_closure)
    obtain ⟨ε,Φ,hε,h₀,hf,hc⟩ := plane_global_flow hx hcpt
    obtain ⟨δ,e,hδ,hle,htest,he⟩ := hv X hx W ho hk hw hsub ε Φ hε h₀ hf hc
    have hi := Ioo_subset_Ioo (neg_le_neg hle) hle
    exact ⟨δ,Φ,e,hδ,h₀,fun x => (hf x).mono hi,
      fun t ht => (h.has_energy_iff_flow hs hx h₀ hf hc (hi ht)).mpr (he t (hi ht) ht),htest⟩

end RemovableSingularityLean.RemovalCriteria
