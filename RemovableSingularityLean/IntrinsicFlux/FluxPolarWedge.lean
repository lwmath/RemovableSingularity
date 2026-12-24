/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxWedgeEstimate
public import RemovableSingularityLean.IntrinsicFlux.FluxDivergence
import RemovableSingularityLean.IntrinsicFlux.FluxFrame
import Mathlib.Tactic.FinCases

/-!
# The exterior derivative estimate on a polar branch

§5. The inverse chart pulls the velocity back to the
surface. The two frame equations hold locally on the surface, and the
coefficient of angular rotation is the logarithmic Jacobi derivative.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "D" => fderiv ℝ

local notation "Q" => ℝ × ℝ

/-- The polar velocity and its positive quarter turn in the local normal chart. -/
@[expose] noncomputable def fluxPolarFrame (A : Q → E3 × E3) (G : E3 → Q)
    (g : E3 → ℝ) (i : Fin 2) (y : E3) : E3 :=
  fluxOrientedFrame (gapLocalNormal g y) (A (G y)).2 i

theorem flux_polar_wedge {S U : Set E3} {A : Q → E3 × E3} {d δ t θ : ℝ}
    {j m : ℝ → ℝ} {G : E3 → Q}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (ht : t ∈ Ioo 0 (2*d))
    (hG : ContDiffAt ℝ 1 G (A (t,θ)).1) (h₀ : G (A (t,θ)).1 = (t,θ))
    (hi : ∀ᶠ q in 𝓝 (t,θ), G (A q).1 = q)
    (hjac : ∀ r ∈ Ico 0 (2*d),
      let L := fderiv ℝ (fun y => (A y).1) (r,θ)
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
      ⟪L (0,1), L (0,1)⟫ = j r ^ 2 ∧ HasDerivAt j (m r) r ∧ r/2 ≤ j r)
    (hback : ∀ᶠ y in 𝓝[S] (A (t,θ)).1, (G y).1 ∈ Ioo 0 (2*d) ∧ (A (G y)).1 = y)
    {g : E3 → ℝ} (hg : defines_surface_at 2 g S (A (t,θ)).1)
    {B : Data → Cov} {L : ℝ} (hb : ContDiff ℝ ∞ B)
    (hL : ∀ p ∈ fluxFrames, ‖D B p‖ ≤ L)
    (hx : (A (t,θ)).1 ∈ closedBall (0 : E3) (1/2)) :
    let x := (A (t,θ)).1
    let N := gapLocalNormal g
    let E := fluxPolarFrame A G g
    let e := fluxOrientedFrame (N x) (A (t,θ)).2
    let p : Data := ((x,N x),e)
    let k := gapBaseCurvature S x
    |fluxWedge B N E x + (m t / j t) * fluxAngularD B p (D N x (e 0))| ≤ 2*L*(k^2+k) := by
  intro x N E e p k
  have hh (r) (h : r ∈ Ioo 0 (2*d)) : r ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans h.1,h.2⟩
  have hmem {r φ : ℝ} (h : r ∈ Ioo 0 (2*d)) :
      ∀ᶠ s in 𝓝 r, (A (s,φ)).1 ∈ S :=
    (isOpen_Ioo.eventually_mem (hh r h)).mono fun s hs' => (hA s hs' φ).1.1
  have hu := (hA t (hh t ht) θ).1
  have he : ∀ᶠ y in 𝓝[S] x, Orthonormal ℝ (fun i => E i y) ∧
      ∀ i, ⟪N y,E i y⟫ = 0 := by
    filter_upwards [hback,(gap_local_normal_eventually hg).filter_mono nhdsWithin_le_nhds]
      with y hy hy'
    have hunit := (hA (G y).1 (hh _ hy.1) (G y).2).1
    have hg' : defines_surface_at 2 g S (A (G y)).1 := hy.2.symm ▸ hy'.2.2.1
    have htan := (flux_unit_normal hs hg' hunit (hmem hy.1)).1
    rw [hy.2] at htan
    exact flux_oriented_frame hy'.2.1 hunit.2.1 htan
  have hvel : DifferentiableAt ℝ (fun y => (A (G y)).2) x :=
    (flux_frame hA isOpen_Ioo (hh t ht) hG h₀ hi).1
  have hd (i) : DifferentiableAt ℝ (E i) x := by
    fin_cases i
    · exact hvel
    have hn := (gap_local_normal_eventually hg).self_of_nhds.1.differentiableAt one_ne_zero
    exact (tubeCrossL.differentiableAt.comp x hn).clm_apply hvel
  have hr : ∀ᶠ r in 𝓝 t, E 0 (A (r,θ)).1 = (A (r,θ)).2 := by
    have hθ : ContinuousAt (fun r => (r,θ)) t := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hθ.eventually hi] with r h
    exact congrArg (fun q => (A q).2) h
  have hdiv : fluxHasDiv S (E 0) x (m t / j t) :=
    flux_divergence hs hp ho hδ hA ht hG h₀ hi hjac .rfl
  have hm := he.self_of_nhdsWithin hu.1
  have hn := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have h := flux_wedge_estimate hb hs hg hu (hmem ht) hr hd hdiv
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2) (hL _ (flux_frames_mem hx hn hm.1 hm.2))
  have heq : (fun i => E i x) = e := by
    funext i
    change fluxOrientedFrame (N x) (A (G x)).2 i = _
    rw [show G x = (t,θ) from h₀]
  dsimp only at h
  have hzero : E 0 (A (t,θ)).1 = e 0 := congrFun heq 0
  rw [heq,hzero] at h
  exact h

end RemovableSingularityLean.IntrinsicFlux
