/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarWedge
public import RemovableSingularityLean.IntrinsicFlux.FluxPolarCancel
import RemovableSingularityLean.IntrinsicFlux.FluxFrame
import RemovableSingularityLean.IntrinsicFlux.FluxFrameRemainder
import RemovableSingularityLean.IntrinsicFlux.FluxFrameRates
import RemovableSingularityLean.IntrinsicFlux.FluxNormalBound
import Mathlib.Tactic.FinCases

/-!
# Deviation of the two frame derivatives from uniform rotation

§5. The tangential rotation coefficient is the
logarithmic Jacobi derivative. The orthogonal remainders for
both columns are bounded by the norm of the shape operator.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_circle_frame {S U : Set E3} {A : Q → E3 × E3} {d δ t θ : ℝ}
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
    (l : ℝ) :
    let x := (A (t,θ)).1
    let E := fluxPolarFrame A G g
    (∀ i, DifferentiableAt ℝ (E i) x) ∧
      ∀ i : Fin 2, ‖D (E i) x (E 1 x) - (1/(l+t)) • ![E 1 x,-E 0 x] i‖ ≤
        |fluxPolarError A l (t,θ)| + gapBaseCurvature S x := by
  intro x E
  let N := gapLocalNormal g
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
  obtain ⟨hc,_,hrate⟩ := flux_frame_rates hs hg hu (hmem ht) hr (hd 0) hdiv hm.1 hm.2
  have hdN := (gap_local_normal_eventually hg).self_of_nhds.1.differentiableAt one_ne_zero
  have hb := flux_frame_remainder hu.1 (hc 1) hn hdN hd (he.mono fun _ h => h.1)
    (he.mono fun _ h => h.2)
  have hk := flux_normal_bound hs hu.1 hg (hm.2 1) (hm.1.1 1)
  refine ⟨hd,fun i => ?_⟩
  let w := ![E 1 x,-E 0 x] i
  have hw : ‖w‖ = 1 := by
    fin_cases i
    · exact hm.1.1 1
    change ‖-E 0 x‖ = 1
    rw [norm_neg]
    exact hm.1.1 0
  have h₀ : ‖D (E i) x (E 1 x) - (m t / j t) • w‖ ≤ gapBaseCurvature S x := by
    rw [← hrate]
    exact (hb i).trans hk
  have h₁ : ‖(m t / j t) • w - (1/(l+t)) • w‖ = |fluxPolarError A l (t,θ)| := by
    rw [← sub_smul,norm_smul,hw,mul_one,Real.norm_eq_abs,flux_polar_rate hs hp ho hδ hA ht hjac]
  rw [add_comm _ (gapBaseCurvature S x)]
  rw [← dist_eq_norm] at h₀ h₁ ⊢
  exact (dist_triangle _ ((m t / j t) • w) _).trans (add_le_add h₀ h₁.le)

end RemovableSingularityLean.IntrinsicFlux
