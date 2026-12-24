/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFVariation
import RemovableSingularityLean.RemovalCriteria.PlaneGlobalFlow
import Mathlib.Tactic.Linarith

/-!
# Stationarity as a varifold identity

§2. The surface definition tests actual flow energies
in relatively compact windows. It is equivalent to vanishing of the
integrated plane-bundle expression for all compactly supported C¹
fields in the open region.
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
  {S V W : Set N} {φ ψ : N → N}
  {F : (x : N) → PlaneAt x → ℝ}
open MeasureTheory
open scoped ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, Plane)
variable [MeasurableSpace N] [BorelSpace N]
variable [IsRiemannianManifold I₃ N]

open RemovalCriteria

theorem sf_stationary_iff (hG : elliptic_integrand G) (hs : embedded_surface S)
    (hp : proper_in S V) (hv : IsOpen V) :
    stationary G S V ↔ ∀ X : (x : N) → TangentSpace I₃ x,
      ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)) →
      IsCompact (closure {x | X x ≠ 0}) → closure {x | X x ≠ 0} ⊆ V →
      (∫ P, avPlaneRate G X P ∂sfSurface hs) = 0 := by
  constructor
  · intro h X hX hk hV
    let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
    obtain ⟨W,ho,hx,hw,hc⟩ := exists_open_between_and_isCompact_closure hk hv hV
    obtain ⟨ε,Φ,a,hε,h₀,hf,ha,hd⟩ := h X hX W ho hc hw hx
    exact (sf_derivative hG hs hp hX ho hc hw hx hε h₀ hf
      (eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) ha)).unique hd
  · intro h X hX W ho hc hw hx
    have hk := hc.of_isClosed_subset isClosed_closure (hx.trans subset_closure)
    obtain ⟨ε,Φ,hε,h₀,hf,_⟩ := plane_global_flow hX hk
    obtain ⟨F,he,_⟩ := existsUnique_plane_integrand hG.1
    obtain ⟨ha,_,hd⟩ := sf_variation hG he hs hp hX ho hc hw hx hε h₀ hf
    rw [h X hX hk (hx.trans (subset_closure.trans hw))] at hd
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) ha)
    rw [Real.ball_eq_Ioo,zero_sub,zero_add] at hsub
    exact ⟨r,Φ,_,hr,h₀,fun x => (hf x).mono (hsub.trans inter_subset_left),
      fun _ ht => (hsub ht).2,hd⟩

/-- The same formula as an integral on the surface, using any choice
of unit normals. Integrability follows even for a nonmeasurable choice
because the integrand is independent of the sign. -/
theorem sf_normal_integral (hG : elliptic_integrand G)
    (hs : embedded_surface S) (hp : proper_in S V)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hk : IsCompact (closure {x | X x ≠ 0})) (hx : closure {x | X x ≠ 0} ⊆ V)
    (hv : IsOpen V)
    (n : (x : N) → TangentSpace I₃ x) (hn : ∀ x ∈ S, ‖n x‖ = 1)
    (ht : ∀ x (h : x ∈ S), normalPlane x (n x) (hn x h) = hs.tangentPlane x h) :
    IntegrableOn (fun x => avRate G X x (n x)) S (surfaceMeasure N) ∧
    (∫ x in S, avRate G X x (n x) ∂surfaceMeasure N) =
      ∫ P, avPlaneRate G X P ∂sfSurface hs := by
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  obtain ⟨W,ho,hx',hw,hc⟩ := exists_open_between_and_isCompact_closure hk hv hx
  obtain ⟨ε,Φ,hε,h₀,hf,_⟩ := plane_global_flow hX hk
  obtain ⟨F,he,_⟩ := existsUnique_plane_integrand hG.1
  have hi := (sf_variation hG he hs hp hX ho hc hw hx' hε h₀ hf).2.1
  have hm := sf_gauss_measurable hs
  have ha : avPlaneRate G X ∘ sfGauss hs =ᵐ[(surfaceMeasure N).restrict S]
      (fun x => avRate G X x (n x)) := by
    refine (ae_restrict_iff' (sf_measurable hs)).mpr (Eventually.of_forall fun x h => ?_)
    rw [Function.comp_apply,sf_gauss hs h,← ht x h]
    exact av_rate_forget hG hX hε h₀ hf ⟨⟨x,n x⟩,hn x h⟩
  refine ⟨(hi.comp_aemeasurable hm).congr ha,?_⟩
  exact (integral_congr_ae ha.symm).trans (integral_map hm hi.aestronglyMeasurable).symm

end RemovableSingularityLean.LocalGeometry
