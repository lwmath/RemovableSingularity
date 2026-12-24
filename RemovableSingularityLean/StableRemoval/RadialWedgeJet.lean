/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialWedgeSurface
public import RemovableSingularityLean.StableRemoval.RadialCritical
import RemovableSingularityLean.LocalGeometry.SVCover
import RemovableSingularityLean.LocalGeometry.LogGapNormalEnergySign
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Continuity of the Stokes integrand in the first jet

§7. Although the polar frame is only measurable, an
alternating density with a prescribed orientation has a continuous
coordinate expression. This permits smooth approximation of the test
without changing the covector or the normal.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
open MeasureTheory RemovalCriteria
local notation "D" => fderiv ℝ
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : Plane)
local notation "Jet" => E3 × (ℝ × E3)

private noncomputable def radialWedgeMap (S : Set E3) (H : E3 → Cov)
    (q : Jet) : E3 →L[ℝ] Cov :=
  q.2.1^2 • fderivWithin ℝ H S q.1 +
    ((2*q.2.1) • innerSL ℝ q.2.2).smulRight (H q.1)

/-- The density of d(f² H dN) as a function of position, value and tangential gradient. -/
@[expose] noncomputable def radialWedgeJet (S : Set E3) (N e : E3 → E3)
    (H : E3 → Cov) (q : Jet) : ℝ :=
  let v := tubeCross (N q.1) (e q.1)
  let A := svShape S N q.1
  let L : E3 →L[ℝ] Cov := q.2.1^2 • fderivWithin ℝ H S q.1 +
    ((2*q.2.1) • innerSL ℝ q.2.2).smulRight (H q.1)
  ‖q.1‖^2 * (L (e q.1) (A v) - L v (A (e q.1)))

theorem radial_wedge_jet_eq {S : Set E3} {N e : E3 → E3} {H : E3 → Cov}
    {f : E3 → ℝ} {x : E3} (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hH : ContDiffOn ℝ 1 H S) (hx : x ∈ S) (hf : DifferentiableWithinAt ℝ f S x) :
    radialWedgeJet S N e H (x,f x,gapBaseGradient S f x) =
      ‖x‖^2 * radialWedge S N e (fun y => f y^2 • H y) x := by
  obtain ⟨g,hg,hN⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  have hn' := hN.self_of_nhdsWithin hx
  obtain ⟨_,hu,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  let q : Jet := (x,f x,gapBaseGradient S f x)
  have hd := hf.hasFDerivWithinAt
  have hh := (hH x hx).differentiableWithinAt one_ne_zero
  have hl := (hd.mul hd).smul hh.hasFDerivWithinAt
  have hL (w) (hw : ⟪N x,w⟫ = 0) : radialWedgeMap S H q w =
      fderivWithin ℝ (fun y => f y^2 • H y) S x w := by
    rw [hn'] at hw
    have hw' : w ∈ tangentConeAt ℝ S x := by
      rw [gap_tangentConeAt_eq hx hg hu (fun z => (ho z).mp)]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw
    have hgrad := radial_gradient_apply hs hx hg hw hd
    simp only [sq]
    change _ = fderivWithin ℝ ((f*f) • H) S x w
    rw [hl.differentiableWithinAt.hasFDerivWithinAt.unique_on hl hw']
    simp only [radialWedgeMap,q,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply,hgrad,smul_eq_mul,sq,two_mul,add_mul,Pi.mul_apply]
  obtain ⟨_,ht⟩ := flux_oriented_frame (hn x hx).1 (he x hx).1 (he x hx).2
  let v := tubeCross (N x) (e x)
  change ‖x‖^2 * (radialWedgeMap S H q (e x) (svShape S N x v) -
    radialWedgeMap S H q v (svShape S N x (e x))) = _
  rw [hL (e x) (he x hx).2,hL v (ht 1)]
  rfl

theorem radial_wedge_jet_continuous {S : Set E3} {N e : E3 → E3} {H : E3 → Cov}
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hH : ContDiffOn ℝ 1 H S) :
    ContinuousOn (radialWedgeJet S N e H) (S ×ˢ univ) := by
  have hcov : ∀ y ∈ S, ∃ p : SVPatch S N, y ∈ p.O := by
    have h := sv_cover hs isOpen_univ (hc.mono inter_subset_left) (fun y hy => hn y hy.1)
    rw [inter_univ] at h
    exact h
  intro q hq
  obtain ⟨p,hp⟩ := hcov _ hq.1
  let Q : Jet → Plane := fun z => p.Q z.1
  let H₀ := H ∘ p.X
  let G := N ∘ p.X
  let T := fun i z => D p.X (Q z) (b i)
  let A := fun i z => D G (Q z) (b i)
  let L := fun i (z : Jet) => (z.2.1 : ℝ)^2 • D H₀ (Q z) (b i) +
    (2*z.2.1*⟪z.2.2,T i z⟫) • H z.1
  let a := fun z : Jet => ⟪N z.1,tubeCross (T 0 z) (T 1 z)⟫
  let J := fun z : Jet => ‖z.1‖^2 * ((L 0 z (A 1 z) - L 1 z (A 0 z)) / a z)
  have hQ (z : Jet) (hz : z.1 ∈ S ∩ p.O) : Q z ∈ Ω p.r ∧ p.X (Q z) = z.1 := by
    rw [p.hiso] at hz
    obtain ⟨y,hy,hy'⟩ := hz
    have h : Q z = y := by unfold Q; rw [← hy',p.hinv y (ball_subset_closedBall hy)]
    rw [h]
    exact ⟨hy,hy'⟩
  have hgc : ContinuousOn G (closedBall 0 p.r) :=
    fun x hx => (p.hN x hx).continuousAt.continuousWithinAt
  obtain ⟨σ,hσ,hori⟩ := tube_orientation p.hc p.hi hgc p.hn (fun x hx i => p.ht x hx (b i))
  have ha (z : Jet) (hz : z.1 ∈ S ∩ p.O) :
      a z ≠ 0 ∧ tubeCross (T 0 z) (T 1 z) = a z • N z.1 := by
    obtain ⟨hy,hy'⟩ := hQ z hz
    have hyc := ball_subset_closedBall hy
    have h : tubeCross (T 0 z) (T 1 z) = (σ * joArea p.X (Q z)) • N z.1 := by
      rw [← hy']
      exact hori _ hyc
    have h' : a z = σ * joArea p.X (Q z) := by
      unfold a
      rw [h,real_inner_smul_right,real_inner_self_eq_norm_sq,(hn _ hz.1).1,one_pow,mul_one]
    rw [h']
    exact ⟨mul_ne_zero (by rcases hσ with h|h <;> simp [h]) (gapJac_pos (p.hi _ hyc)).ne',h⟩
  obtain ⟨hQq,_⟩ := hQ q ⟨hq.1,hp⟩
  have hcont : ContinuousWithinAt J (S ×ˢ univ) q := by
    have hQc : ContinuousAt Q q := p.hQ.continuous.continuousAt.comp continuousAt_fst
    have hsub := ball_subset_closedBall hQq
    have ht (i) : ContinuousAt (T i) q :=
      (((p.hc _ hsub).continuousAt_fderiv (by decide)).comp hQc).clm_apply continuousAt_const
    have ha' (i) : ContinuousAt (A i) q :=
      (((p.hN _ hsub).continuousAt_fderiv one_ne_zero).comp hQc).clm_apply continuousAt_const
    have hc' : ContDiffOn ℝ 1 p.X (Ω p.r) :=
      fun z hz => ((p.hc z (ball_subset_closedBall hz)).of_le (by decide)).contDiffWithinAt
    have hH₀ : ContDiffAt ℝ 1 H₀ (Q q) :=
      (hH.comp hc' (fun _ hz => (sv_patch_mem p hz).1)).contDiffAt (isOpen_ball.mem_nhds hQq)
    have hL (i) : ContinuousAt (fun z => D H₀ (Q z) (b i)) q :=
      ((hH₀.continuousAt_fderiv one_ne_zero).comp hQc).clm_apply continuousAt_const
    have hH' : ContinuousWithinAt (fun z : Jet => H z.1) (S ×ˢ univ) q :=
      (hH.continuousOn _ hq.1).comp continuousWithinAt_fst (fun _ h => h.1)
    have hn' : ContinuousWithinAt (fun z : Jet => N z.1) (S ×ˢ univ) q :=
      (hc _ hq.1).comp continuousWithinAt_fst (fun _ h => h.1)
    have hL' (i) : ContinuousWithinAt (L i) (S ×ˢ univ) q := by
      unfold L
      exact ((continuousWithinAt_snd.fst.pow 2).smul (hL i).continuousWithinAt).add
        (((continuousWithinAt_const.mul continuousWithinAt_snd.fst).mul
          (continuousWithinAt_snd.snd.inner (𝕜 := ℝ) (ht i).continuousWithinAt)).smul hH')
    have hcross : ContinuousAt (fun z => tubeCross (T 0 z) (T 1 z)) q :=
      (tubeCrossL.continuous.continuousAt.comp (ht 0)).clm_apply (ht 1)
    exact (continuousWithinAt_fst.norm.pow 2).mul
      ((((hL' 0).clm_apply (ha' 1).continuousWithinAt).sub
        ((hL' 1).clm_apply (ha' 0).continuousWithinAt)).div
          (hn'.inner (𝕜 := ℝ) hcross.continuousWithinAt) (ha _ ⟨hq.1,hp⟩).1)
  refine hcont.congr_of_eventuallyEq_of_mem ?_ hq
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuousAt_fst.eventually (p.ho.eventually_mem hp))] with z hz hz'
  obtain ⟨hy,hy'⟩ := hQ z ⟨hz.1,hz'⟩
  have hyc := ball_subset_closedBall hy
  have hmem := (sv_patch_mem p hy).1
  have hd := ((hH _ hmem).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hD : D H₀ (Q z) = (fderivWithin ℝ H S z.1).comp (D p.X (Q z)) := by
    rw [← hy']
    exact (hd.comp_hasFDerivAt _ ((p.hc _ hyc).differentiableAt (by decide)).hasFDerivAt
      ((isOpen_ball.eventually_mem hy).mono fun _ hv => (sv_patch_mem p hv).1)).fderiv
  have hA (i) : A i z = svShape S N z.1 (T i z) := by
    rw [← hy']
    exact (sv_shape_chart p hy (b i)).symm
  have hL (i) : L i z = radialWedgeMap S H z (T i z) := by
    simp only [L,hD,radialWedgeMap,T,ContinuousLinearMap.comp_apply,add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,smul_eq_mul]
  have ht (i) : ⟪N z.1,T i z⟫ = 0 := by
    rw [← hy']
    exact p.ht _ hyc (b i)
  obtain ⟨hne,hcross⟩ := ha z ⟨hz.1,hz'⟩
  have h := radial_wedge_frame (hn _ hz.1).1 (he _ hz.1).1 (he _ hz.1).2
    (ht 0) (ht 1) hcross (radialWedgeMap S H z) (svShape S N z.1)
  unfold J
  rw [hL,hL,hA,hA,h,mul_div_cancel_left₀ _ hne]
  rfl

end RemovableSingularityLean.StableRemoval
