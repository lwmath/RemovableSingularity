/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandImplicit
public import RemovableSingularityLean.Weights.BandChartNormal
public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local retraction along the central normal

§6. The local intersection agrees with the identity on the
surface. Its differential takes values in the tangent plane and
differs from the identity by a multiple of the fixed normal.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Topology LocalGeometry
open scoped RealInnerProductSpace

theorem band_retract {S : Set E3} {x : E3} (hs : embedded_surface S) (hx : x ∈ S)
    (h0 : 0 < ‖x‖) :
    ∃ p : E3 → E3, p x = x ∧ ContDiffAt ℝ 1 p x ∧
      (∀ᶠ z in 𝓝 x, p z ∈ S) ∧ (∀ᶠ z in 𝓝[S] x, p z = z) ∧
      HasFDerivAt p (svProj (gapBaseNormal S x x)) x := by
  let n := gapBaseNormal S x x
  obtain ⟨f,hf,he⟩ := exists_tangent_equation hs hx
  have hn : ‖n‖ = 1 := norm_gapBaseNormal hs hx
  have hker (v : E3) : fderiv ℝ f x v = 0 ↔ ⟪n,v⟫ = 0 := by
    rw [show n = gapLocalNormal f x by rw [← he]]
    exact (gap_local_normal_eventually hf).self_of_nhds.2.2.2 v
  have hd : fderiv ℝ f x n ≠ 0 := by
    rw [Ne,hker,real_inner_self_eq_norm_sq,hn,one_pow]
    exact one_ne_zero
  have hzero (z : E3) : bandPoint z n 0 = z := by simp [bandPoint]
  obtain ⟨a,ha,hac,hm,hu⟩ := band_implicit (p := id) (n := fun _ => n) (z := x)
    (t := 0) (S := S) (f := f) contDiffAt_id contDiffAt_const h0
    (by rw [hzero]; exact hx) (by rw [hzero]; exact hf) (by rw [hzero]; exact hd)
  let g := fun z => a z * ‖z‖
  let p := fun z => z + g z • n
  have hpx : p x = x := by simp [p,g,ha]
  have hg : ContDiffAt ℝ 1 g x := hac.mul (contDiffAt_norm ℝ (norm_pos_iff.mp h0))
  have hp : ContDiffAt ℝ 1 p x := contDiffAt_id.add (hg.smul contDiffAt_const)
  refine ⟨p,hpx,hp,hm,?_,?_⟩
  · have hl : Tendsto (fun z : E3 => (z,(0 : ℝ))) (𝓝 x) (𝓝 (x,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hl.eventually hu)] with z hz hz'
    have h : 0 = a z := hz' (by change bandPoint z n 0 ∈ S; rwa [hzero])
    change bandPoint z n (a z) = z
    rw [← h,hzero]
  have hdp : HasFDerivAt p (ContinuousLinearMap.id ℝ E3 +
      (fderiv ℝ g x).smulRight n) x :=
    (hasFDerivAt_id _).add ((hg.differentiableAt one_ne_zero).hasFDerivAt.smul_const n)
  have hf' : defines_surface_at 2 f S (p x) := by rwa [hpx]
  have hz : f ∘ p =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    (hm.and (hp.continuousAt.eventually hf'.2.2)).mono fun _ hz => hz.2.mp hz.1
  have hc : ContDiffAt ℝ 2 f (p x) := hf'.1.contDiffAt
  have hcomp := ((hc.differentiableAt (by decide)).hasFDerivAt.comp x hdp).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hz)
  rw [hpx] at hcomp
  convert hdp using 1
  apply ContinuousLinearMap.ext
  intro v
  have ho : ⟪n,v + fderiv ℝ g x v • n⟫ = 0 :=
    (hker _).mp (DFunLike.congr_fun hcomp v)
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one] at ho
  change v - ⟪n,v⟫ • n = v + fderiv ℝ g x v • n
  rw [eq_neg_of_add_eq_zero_right ho,neg_smul,sub_eq_add_neg]

end RemovableSingularityLean.Weights
