/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVTransport
import Mathlib.Tactic.Ring

/-!
# Chart representation of an intrinsic deformation

§2. Both formulae apply to the actual derivative of the
deformation, simultaneously on all planes with the same base point.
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
open RemovalCriteria
local notation "End₃" => E3 →L[ℝ] E3
local notation "J" => (E3 × E3) × (E3 × (E3 →L[ℝ] E3))
local notation "T" => TangentBundle I₃ N

private theorem av_compare_map
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G)
    {x : N} {y w : E3} {M : End₃} (hy : y ∈ e.target) (hw : w ∈ e.target)
    (hM : 0 < (spatialMatrix M).det)
    (L : TangentSpace I₃ (e.symm y) →L[ℝ] TangentSpace I₃ x)
    (hx : x = e.symm w) (h : HEq (L ∘L chartLift e y) (chartLift e w ∘L M))
    (n : TangentSpace I₃ (e.symm y)) (hn : ‖n‖ = 1) :
    let z := avCoord e ⟨⟨e.symm y,n⟩,hn⟩
    Function.Bijective L ∧
    (TotalSpace.mk' E3 x (avArea L n) : T) = avChartArea e ((y,z),w,M) ∧
    G x (avArea L n) = avChartValue e G ((y,z),w,M) := by
  subst x
  intro z
  have heq : ∀ v, L (chartLift e y v) = chartLift e w (M v) :=
    fun v => DFunLike.congr_fun (eq_of_heq h) v
  obtain ⟨hi,ha⟩ := avArea_chart he hs hy hw hM heq
  have hz : chartNormal e y z = n := av_coord_apply he hs hy n hn
  have hv := ha z
  rw [hz] at hv
  refine ⟨hi,?_,?_⟩
  · rw [hv]
    simp only [avChartArea,map_smul]
  · rw [hv,hG.1,abs_of_pos (div_pos (chartWeight_pos he hs hw) (chartWeight_pos he hs hy))]
    unfold avChartValue chartIntegrand
    dsimp only
    ring

theorem av_compare
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) (p : AVUnit N) (hp : p.val.1 ∈ e.source)
    {t : ℝ} {w : E3} {M : End₃} (hw : w ∈ e.target) (hM : 0 < (spatialMatrix M).det)
    (hx : Φ t (e.symm (e p.val.1)) = e.symm w)
    (h : HEq (mfderiv I₃ I₃ (Φ t) (e.symm (e p.val.1)) ∘L chartLift e (e p.val.1))
      (chartLift e w ∘L M)) :
    Function.Bijective (mfderiv I₃ I₃ (Φ t) p.val.1) ∧
    avMoved (Φ t) p = avChartArea e ((e p.val.1,avCoord e p),w,M) ∧
    avValue G Φ t p = avChartValue e G ((e p.val.1,avCoord e p),w,M) := by
  obtain ⟨⟨x,n⟩,hn⟩ := p
  change x ∈ e.source at hp
  obtain ⟨y,hy,rfl⟩ := e.symm.surjOn hp
  change HEq (mfderiv I₃ I₃ (Φ t) (e.symm (e (e.symm y))) ∘L chartLift e (e (e.symm y)))
    (chartLift e w ∘L M) at h
  rw [e.right_inv hy] at h
  simp only [e.right_inv hy] at hx ⊢
  exact av_compare_map he hs hG hy hw hM _ hx h n hn

end RemovableSingularityLean.LocalGeometry
