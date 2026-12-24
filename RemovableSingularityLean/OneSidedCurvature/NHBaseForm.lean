/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapChart
public import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
public import RemovableSingularityLean.LocalGeometry.LogGapEquation
import RemovableSingularityLean.LocalGeometry.LogGapJetContinuity
import RemovableSingularityLean.LocalGeometry.LogGapVariation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Integrability of the second variation on a graph patch

§2. Differentiation acts only on the height and slope.
Continuity of the shape, frame and test jets suffices on compact subsets.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 3)
local notation "V" => ℝ × E
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

private theorem nh_partial_at {A X Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : A → X → Y} {k : ℕ∞ω} {a : A} {x : X}
    (hF : ContDiffAt ℝ (k+1) (Function.uncurry F) (a,x)) :
    ContDiffAt ℝ k (Function.uncurry fun b => D (F b)) (a,x) :=
  ContDiffAt.fderiv (f := fun z : A × X => F z.1) (g := Prod.snd)
    (hF.comp ((a,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd le_rfl

private theorem nh_cofactor_continuous : Continuous gapFrameCofactor := by
  let L : Shape ≃ₗ[ℝ] E →L[ℝ] E :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have ht : Continuous (fun A : Shape => A.adjugate.transpose) :=
    continuous_id.matrix_adjugate.matrix_transpose
  exact L.toLinearMap.continuous_of_finiteDimensional.comp ht

local notation "Params" => W × W × (E →L[ℝ] W) × (E →L[ℝ] E) × ℝ × ℝ

variable {X n : E → W} {s : Set E} {i : E → E →ₗᵢ[ℝ] W} {e : E → E ≃L[ℝ] E}
  {A : E → Shape} {G : W × W → ℝ} {h ψ : E → ℝ}

private theorem nh_base_continuous (hX : ContinuousOn X s) (hn : ContinuousOn n s)
    (hi : ∀ v, ContinuousOn (fun x => i x v) s) (hA : ContinuousOn A s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 2 G (X x,n x)) :
    ContinuousOn (fun x => D (D (gapFrameDensity G X n i A x)) 0) s := by
  let P : E → Params := fun x => (X x,n x,(i x).toContinuousLinearMap,
    gapFrameCofactor (A x),(A x).trace,(A x).det)
  let J : Params → V → W × W := fun r p =>
    (r.1 + p.1 • r.2.1,(1+p.1*r.2.2.2.2.1+p.1^2*r.2.2.2.2.2) • r.2.1 -
      r.2.2.1 (p.2+p.1 • r.2.2.2.1 p.2))
  let F : Params → V → ℝ := fun r => G ∘ J r
  have hP : ContinuousOn P s := by
    have hc : ContinuousOn (fun x => (i x).toContinuousLinearMap) s :=
      continuousOn_clm_apply.mpr hi
    exact hX.prodMk (hn.prodMk (hc.prodMk ((nh_cofactor_continuous.comp_continuousOn' hA).prodMk
      ((continuous_id.matrix_trace.comp_continuousOn' hA).prodMk
        (continuous_id.matrix_det.comp_continuousOn' hA)))))
  have hj : ContDiff ℝ 2 (Function.uncurry J) := by
    unfold J Function.uncurry
    fun_prop
  have he (x : E) : gapFrameDensity G X n i A x = F (P x) := by
    funext p
    change _ = G (gapJet (X x) (n x) (i x) (gapFrameCofactor (A x)) (A x).trace (A x).det p)
    rw [gapJet_eq_of_frame]
    rfl
  simp_rw [he]
  intro x hx
  have hF : ContDiffAt ℝ 2 (Function.uncurry F) (P x,0) := by
    have hG : ContDiffAt ℝ 2 G (Function.uncurry J (P x,0)) := by
      simpa only [Function.uncurry,J,P,Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero,zero_mul,
        zero_pow (by decide : 2 ≠ 0),one_smul,map_zero,sub_zero] using hg x hx
    exact hG.comp (P x,0) hj.contDiffAt
  have hd := nh_partial_at (F := F) (k := 1) hF
  have hdd := nh_partial_at (F := fun r => D (F r)) (k := 0) hd
  exact hdd.continuousAt.comp_continuousWithinAt (f := fun y => (P y,(0 : V)))
    ((hP x hx).prodMk (continuousWithinAt_const (b := (0 : V))))

/-- The base Hessian paired with the height jet and a compact test
jet is integrable with respect to the actual induced area measure. -/
theorem nh_base_integrable (hs : IsOpen s) (hX : ContDiffOn ℝ 1 X s)
    (hn : ContinuousOn n s) (hi : ∀ v, ContinuousOn (fun x => i x v) s)
    (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s) (hA : ContinuousOn A s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 2 G (X x,n x))
    (hh : ContDiffOn ℝ 1 h s) (hc : HasCompactSupport (s.domRestrict ψ))
    (hψ : ContDiffOn ℝ 1 ψ s) :
    let R := fun x => gapRaise (e x).symm
    let F := gapFrameDensity G X n i A
    IntegrableOn (fun x => D (D (F x)) 0 (gapTestJet R h x) (gapTestJet R ψ x)) s
      (gapParamArea X) := by
  intro R F
  have h₀ := nh_base_continuous hX.continuousOn hn hi hA hg
  have h₁ := (h₀.clm_apply (continuousOn_gapTestJet hs he hh)).clm_apply
    (continuousOn_gapTestJet hs he hψ)
  obtain ⟨k,hk,hks,hz⟩ := gapTestJet_support (T := fun _ => E) hs hc R
  have hμ := gapParamArea_lt_top hk fun x hx => hX.contDiffAt (hs.mem_nhds (hks hx))
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (h₁.mono hks)
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := k) ?_ hs.measurableSet ?_
  · refine IntegrableOn.of_bound hμ ((h₁.mono hks).aestronglyMeasurable hk.measurableSet) C ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx using hC x hx
  · intro x hx
    rw [hz x hx,map_zero]

end RemovableSingularityLean.OneSidedCurvature
