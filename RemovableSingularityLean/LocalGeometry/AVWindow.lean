/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVIncrement
public import RemovableSingularityLean.LocalGeometry.AVAreaFinite

/-!
# Differentiating the pushed varifold

§2. On a window containing the support, the change in
integrated energy is exactly the integral of the change in density.
Only the original mass on this window needs to be finite.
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

variable [MeasurableSpace N] [BorelSpace N] {W : Set N}

omit [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N] in
theorem av_preserves_window
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    {t : ℝ} (ht : t ∈ Ioo (-ε) ε) (hs : closure {x | X x ≠ 0} ⊆ W)
    (x : N) : Φ t x ∈ W ↔ x ∈ W := by
  have hh (y : N) (hy : y ∉ W) : Φ t y = y :=
    variation_flow_fixed hX h₀ hf (by
      by_contra hn
      exact hy (hs (subset_closure hn))) ht
  constructor
  · intro hm
    by_contra hn
    rw [hh x hn] at hm
    exact hn hm
  · intro hm
    by_contra hn
    apply hn
    rwa [variation_flow_injective hX h₀ hf ht (hh (Φ t x) hn)]

omit [IsManifold I₃ ∞ N] [MeasurableSpace N] [BorelSpace N]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
theorem av_value_initial (he : extends_plane_integrand G F) (h₀ : Φ 0 = id)
    (P : AVPlane N) : avValue G Φ 0 (avRep P) = F P.base P.plane := by
  rw [avValue,h₀,mfderiv_id,avArea_id]
  have h := he.unit _ _ (avRep P).property
  exact h.trans (congrArg (fun Q : AVPlane N => F Q.base Q.plane) (av_forget_rep P))

theorem av_window
    (hG : elliptic_integrand G) (he : extends_plane_integrand G F)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hk : IsCompact (closure {x | X x ≠ 0}))
    (hε : 0 < ε) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (hW : MeasurableSet W) (hc : IsCompact (closure W))
    (hs : closure {x | X x ≠ 0} ⊆ W)
    (hm : μ {P : AVPlane N | P.base ∈ W} < ⊤) :
    (∀ᶠ t in 𝓝 0, IntegrableOn (fun P : AVPlane N => F P.base P.plane)
      {P | P.base ∈ W} (avPush (Φ t) μ)) ∧ Integrable (avPlaneRate G X) μ ∧
    HasDerivAt (fun t => ∫ P in {P : AVPlane N | P.base ∈ W},
      F P.base P.plane ∂avPush (Φ t) μ) (∫ P, avPlaneRate G X P ∂μ) 0 := by
  let S := {P : AVPlane N | P.base ∈ W}
  let f := fun P : AVPlane N => F P.base P.plane
  have hm' : μ {P : AVPlane N | P.base ∈ closure {x | X x ≠ 0}} < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun _ hx => hs hx)) hm
  obtain ⟨hi,hr,hd⟩ := av_variation hG hX hk hε h₀ hf hm'
  have hu := av_uniform hX hk hε h₀ hf
    (fun p => (av_pointwise hG hX hε h₀ hf p).2.mono fun _ h => h.2)
  have heq : ∀ᶠ t in 𝓝 0, IntegrableOn f S (avPush (Φ t) μ) ∧
      (∫ P in S, f P ∂avPush (Φ t) μ) = (∫ P, avChange G Φ t P ∂μ) + ∫ P in S, f P ∂μ := by
    filter_upwards [hu,hi,Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht ht' htε
    obtain ⟨hL,hI,hJ⟩ := ht
    have hw := av_preserves_window hX h₀ hf htε hs
    refine ⟨av_push_finite hG he _ _ hL hI hJ hW hc hm hw,?_⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
      (f := avChange G Φ t) (fun P hP => av_change_fixed hX h₀ hf htε P (fun h => hP (hs h))),
      ← integral_add ht'.integrableOn (av_plane_integrable hG he μ hW hc hm)]
    apply (av_push_window he _ μ hL hI.measurable hJ.measurable
      (av_plane_continuous hG he).measurable hW hw).trans
    apply integral_congr_ae
    refine Eventually.of_forall fun P => ?_
    change avValue G Φ t (avRep P) = avChange G Φ t P + F P.base P.plane
    rw [avChange,av_value_initial he h₀,sub_add_cancel]
  exact ⟨heq.mono fun _ h => h.1,hr,
    (hd.add_const (∫ P in S, f P ∂μ)).congr_of_eventuallyEq (heq.mono fun _ h => h.2)⟩

end RemovableSingularityLean.LocalGeometry
