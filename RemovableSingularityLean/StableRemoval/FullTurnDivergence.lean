/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVCover
public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
import RemovableSingularityLean.LocalGeometry.SVSmooth
import RemovableSingularityLean.LocalGeometry.SVWeightedIntegral
import RemovableSingularityLean.LocalGeometry.SVTransfer
import RemovableSingularityLean.LocalGeometry.SVGlue
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Weak divergence of the angular velocity

§7. In an oriented chart the derivative of a test in
the direction n × x, multiplied by the area density, is the signed
Jacobian of the squared radius divided by two and the test. Its
integral vanishes by commuting the two coordinate derivatives.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "μ" => surfaceMeasure E3

variable {S k : Set E3} {N : E3 → E3} {u : E3 → ℝ}

private theorem full_turn_cross (a c x : E3) :
    tubeCross (tubeCross a c) x = ⟪x,a⟫ • c - ⟪x,c⟫ • a := by
  simp only [tubeCross, WithLp.ofLp_toLp, cross_cross_eq_smul_sub_smul,
    WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private theorem full_turn_commute {r : ℝ} {X : Plane → E3} {W : Plane → E3 →L[ℝ] ℝ}
    {R : Plane → ℝ} (hc : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 X x)
    (hw : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 W x) (hk : HasCompactSupport W)
    (ht : tsupport W ⊆ ball 0 r)
    (he : ∀ x ∈ ball 0 r, D W x (b 1) (D X x (b 0)) - D W x (b 0) (D X x (b 1)) = R x) :
    IntegrableOn R (ball 0 r) ∧ (∫ x in ball 0 r, R x) = 0 := by
  let V : Fin 2 → Fin 2 → Plane → E3 →L[ℝ] ℝ := ![![0,0],![W,0]]
  refine sv_weighted_divergence (V := V) (G := 0) ?_ ?_ hc ?_
  · intro j i
    fin_cases j <;> fin_cases i
    · exact ⟨fun _ _ => contDiffAt_const,HasCompactSupport.zero,by simp [V]⟩
    · exact ⟨fun _ _ => contDiffAt_const,HasCompactSupport.zero,by simp [V]⟩
    · exact ⟨hw,hk,ht⟩
    · exact ⟨fun _ _ => contDiffAt_const,HasCompactSupport.zero,by simp [V]⟩
  · intro j
    exact ⟨fun _ _ => contDiffAt_const,HasCompactSupport.zero,by simp⟩
  intro x hx
  simpa [V,Fin.sum_univ_two] using he x hx

private theorem full_turn_patch (p : SVPatch S N) (hm : MeasurableSet S)
    (hu : ContDiff ℝ 1 u) (ht : tsupport u ⊆ p.O) :
    let d := fun y => D u y (tubeCross (N y) y)
    IntegrableOn d S μ ∧ (∫ y in S, d y ∂μ) = 0 := by
  intro d
  obtain ⟨v,hv,hk,hvt,hv'⟩ := sv_pull_weight p hu ht
  obtain ⟨σ,hσ,ho⟩ := tube_orientation (N := N ∘ p.X) p.hc p.hi
    (fun z hz => (p.hN z hz).continuousAt.continuousWithinAt) p.hn
    (fun x hx i => p.ht x hx (b i))
  have hs : σ ≠ 0 := by rcases hσ with h|h <;> simp [h]
  let W := fun z => v z • innerSL ℝ (p.X z)
  have hc (z) (hz : z ∈ closedBall 0 p.r) : ContDiffAt ℝ 1 p.X z :=
    (p.hc z hz).of_le (by decide)
  have hw (z) (hz : z ∈ closedBall 0 p.r) : ContDiffAt ℝ 1 W z :=
    (hv z hz).smul ((innerSL ℝ (E := E3)).contDiff.contDiffAt.comp z (hc z hz))
  have hw' : tsupport W ⊆ tsupport v := by
    refine closure_mono fun x hx h => hx ?_
    simp [W,h]
  let R := fun z => joArea p.X z * d (p.X z)
  have hpt (z) (hz : z ∈ ball 0 p.r) :
      D W z (b 1) (D p.X z (b 0)) - D W z (b 0) (D p.X z (b 1)) = σ * R z := by
    have hz' := ball_subset_closedBall hz
    have hd := (hc z hz').differentiableAt one_ne_zero
    have hev : v =ᶠ[𝓝 z] u ∘ p.X :=
      (isOpen_ball.eventually_mem hz).mono fun y hy => (hv' y hy).1
    have hvd := ((hu.differentiable one_ne_zero _).hasFDerivAt.comp z
      hd.hasFDerivAt).congr_of_eventuallyEq hev
    have hW := hvd.smul ((innerSL ℝ (E := E3)).hasFDerivAt.comp z hd.hasFDerivAt)
    have hrot : (σ * joArea p.X z) • tubeCross (N (p.X z)) (p.X z) =
        ⟪p.X z,D p.X z (b 0)⟫ • D p.X z (b 1) -
        ⟪p.X z,D p.X z (b 1)⟫ • D p.X z (b 0) := by
      rw [← full_turn_cross,ho z hz',
        ← tubeCrossL_apply ((σ * joArea p.X z) • (N ∘ p.X) z) (p.X z),map_smul]
      rfl
    have hdrot := congrArg (D u (p.X z)) hrot
    simp only [map_smul,map_sub,smul_eq_mul] at hdrot
    change D (v • ((innerSL ℝ) ∘ p.X)) z _ _ - D (v • ((innerSL ℝ) ∘ p.X)) z _ _ = _
    rw [hW.fderiv]
    simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply,Function.comp_apply,smul_eq_mul]
    change v z * ⟪D p.X z (b 1),D p.X z (b 0)⟫ +
        D u (p.X z) (D p.X z (b 1)) * ⟪p.X z,D p.X z (b 0)⟫ -
      (v z * ⟪D p.X z (b 0),D p.X z (b 1)⟫ +
        D u (p.X z) (D p.X z (b 0)) * ⟪p.X z,D p.X z (b 1)⟫) = _
    rw [real_inner_comm (D p.X z (b 1)) (D p.X z (b 0))]
    unfold R d
    rw [← mul_assoc,hdrot]
    ring
  obtain ⟨hi,hz⟩ := full_turn_commute (R := fun z => σ * R z) hc hw
    (hk.of_isClosed_subset (isClosed_tsupport _) hw') (hw'.trans hvt) hpt
  rw [integral_const_mul] at hz
  refine sv_area_zero p hm ?_ ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hs) R).mp hi)
    ((mul_eq_zero.mp hz).resolve_left hs)
  intro x _ hx
  have hx' : x ∉ tsupport u := fun h => hx (ht h)
  simp [d,fderiv_of_notMem_tsupport ℝ hx']

/-- The angular derivative of every compactly supported C¹ surface test
has zero integral, without any condition on critical levels. -/
theorem full_turn_ibp (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hk : IsCompact k) (hks : k ⊆ S) (hu : ContDiff ℝ 1 u) (ht : S ∩ tsupport u ⊆ k) :
    let d := fun x => D u x (tubeCross (N x) x)
    IntegrableOn d S μ ∧ (∫ x in S, d x ∂μ) = 0 := by
  intro d
  have hm := measurableSet_gap_surface hs
  have hcov : ∀ y ∈ S, ∃ p : SVPatch S N, y ∈ p.O := by
    have h := sv_cover hs isOpen_univ (hc.mono inter_subset_left) (fun y hy => hn y hy.1)
    rw [inter_univ] at h
    exact h
  let C := fun y => u y • innerSL ℝ (tubeCross (N y) y)
  refine sv_glue (C := C) hm hcov hk hks ?_ ?_
  · intro y hy hyk
    have hz : y ∉ tsupport u := fun h => hyk (ht ⟨hy,h⟩)
    simp [C,d,image_eq_zero_of_notMem_tsupport hz,fderiv_of_notMem_tsupport ℝ hz]
  intro p w hw hw'
  obtain ⟨hi,hz⟩ := full_turn_patch p hm (hw.mul hu) (tsupport_mul_subset_left.trans hw')
  have he : EqOn (fun y => D (w*u) y (tubeCross (N y) y))
      (fun y => w y * d y + C y (gradient w y)) S := by
    intro y _
    dsimp only
    rw [fderiv_mul (hw.differentiable one_ne_zero y) (hu.differentiable one_ne_zero y)]
    simp only [C,d,add_apply,smul_apply,smul_eq_mul]
    congr 2
    change D w y (tubeCross (N y) y) = ⟪tubeCross (N y) y,gradient w y⟫
    rw [real_inner_comm,inner_gradient_left]
  exact ⟨hi.congr_fun he hm,(setIntegral_congr_fun hm he.symm).trans hz⟩

end RemovableSingularityLean.StableRemoval
