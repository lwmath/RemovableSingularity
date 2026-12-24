/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLocal
public import RemovableSingularityLean.LocalGeometry.JOPotential
import RemovableSingularityLean.OneSidedCurvature.NHSheetOrientation
import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.LocalGeometry.JOTangent
import RemovableSingularityLean.LocalGeometry.JOTranslateTrace
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.RemovalCriteria.WhiteData
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The potential in the first component of the residual

§2 and §7. Evaluate the potential using any
orthonormal tangent frame. The two possible signs of the local
normal give the same coefficient. The uniform lower bound uses
the joint derivative bounds only on the physical band.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff

variable {S : Set E3} {F : E3 → E3 → ℝ}

local notation "ν" => (fun x => gapBaseNormal S x x)
local notation "A" => (fun x => gapTangentialShape S (gapBaseNormal S x) x)
local notation "Q" => (fun x (e : Fin 2 → E3) => joQ F (x,ν x) e (fun i => A x (e i)))
local notation "D" => fderiv ℝ

private theorem band_moment_potential_local {x : E3} {g : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (hh : ∀ y z (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z))
    {e : Fin 2 → E3} (he : Orthonormal ℝ e) (ht : ∀ i, ⟪ν x,e i⟫ = 0)
    {b : Fin 2 → E3} (hb : Orthonormal ℝ b) (hu : ∀ i, ⟪gapLocalNormal g x,b i⟫ = 0) :
    let N := gapLocalNormal g
    Q x e = joQ F (x,N x) b (fun i => D N x (b i)) := by
  intro N
  have hn := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have hn' := norm_gapBaseNormal hs hx
  have hb' (i) : ⟪ν x,b i⟫ = 0 := by
    dsimp only
    rcases tube_local_shape hs hx hg with h | h
    · rw [h.1,hu]
    rw [h.1,inner_neg_left,hu,neg_zero]
  have hid := orthonormal_iff_ite.mp he
  have h₁ := jo_dual_shape hn' ht ht hid hb hb' ((joP F (x,ν x)).comp (A x)) (A x)
  have h₂ := jo_dual_shape hn' ht ht hid hb hb' (D (joP F) (x,ν x) (ν x,0)) (A x)
  simp only [ContinuousLinearMap.comp_apply] at h₁
  have heq : Q x e = Q x b := by
    dsimp only at h₁ h₂ ⊢
    rw [joQ,joQ,joR,joR,h₁,h₂]
  rw [heq]
  let L := (D N x).comp (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (N x)).smulRight (N x))
  have hl (i) : L (b i) = D N x (b i) := by
    change D N x (b i - ⟪N x,b i⟫ • N x) = _
    rw [hu,zero_smul,sub_zero]
  change joQ F (x,ν x) b (fun i => A x (b i)) = _
  rcases tube_local_shape hs hx hg with ⟨h,h'⟩|⟨h,h'⟩
  · change A x = L at h'
    change ν x = N x at h
    rw [h,h']
    simp only [hl]
  change A x = -L at h'
  have hj := nh_jacobi_neg hh (hf _ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)))
    b (fun i => D N x (b i)) 1 0 0
  simp [joJacobi,joDiv] at hj
  change ν x = -N x at h
  rw [h,h']
  simp only [neg_apply,hl]
  exact hj

theorem band_moment_potential (hs : embedded_surface S)
    (hh : ∀ y z (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ x ∈ S, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z)) :
    ∃ q : E3 → ℝ, ContinuousOn q S ∧ ∀ x ∈ S,
      ∃ e : Fin 2 → E3, Orthonormal ℝ e ∧ (∀ i, ⟪ν x,e i⟫ = 0) ∧ q x = Q x e := by
  classical
  have h (x) (hx : x ∈ S) := jo_patch_frame (norm_gapBaseNormal hs hx)
  let e (x : E3) : Fin 2 → E3 := if hx : x ∈ S then (h x hx).choose else 0
  have he (x) (hx : x ∈ S) : Orthonormal ℝ (e x) ∧ ∀ i, ⟪ν x,e x i⟫ = 0 := by
    unfold e
    rw [dite_eq_left hx]
    exact (h x hx).choose_spec
  refine ⟨fun x => Q x (e x),?_,fun x hx => ⟨e x,(he x hx).1,(he x hx).2,rfl⟩⟩
  intro x hx
  obtain ⟨g,hg⟩ := hs x hx
  obtain ⟨b,hb,hb'⟩ := higher_local_frame hg
  let N := gapLocalNormal g
  let Z := fun y => (y,N y)
  let U := fun y i => D N y (b y i)
  have hn := (gap_local_normal_eventually hg).self_of_nhds
  have hN : ContDiffAt ℝ 1 N x := hn.1
  have hZ : ContinuousAt Z x := continuousAt_id.prodMk hN.continuousAt
  have hF := RemovalCriteria.white_coefficients_smooth
    (hf x hx _ (norm_ne_zero_iff.mp (hn.2.1.trans_ne one_ne_zero)))
  have hp : ContinuousAt (fun y => joP F (Z y)) x :=
    hF.fst.continuousAt.comp (f := Z) hZ
  have hp' : ContinuousAt (fun y => D (joP F) (Z y)) x :=
    (hF.fst.continuousAt_fderiv one_ne_zero).comp (f := Z) hZ
  have hh' : ContinuousAt (fun y => D (joH F) (Z y)) x :=
    (hF.snd.continuousAt_fderiv one_ne_zero).comp (f := Z) hZ
  have hd : ContinuousAt (fun y => (N y,(0:E3))) x :=
    hN.continuousAt.prodMk continuousAt_const
  have hr (i) := (contDiffAt_pi.mp hb i).continuousAt
  have hu (i) : ContinuousAt (fun y => U y i) x :=
    (hN.continuousAt_fderiv one_ne_zero).clm_apply (hr i)
  have hc : ContinuousAt (fun y => joQ F (Z y) (b y) (U y)) x := by
    have h₁ (i) := (hp.clm_apply (hu i)).clm_apply (hu i)
    have hp₁ : ContinuousAt (fun y => D (joP F) (Z y) (N y,0)) x := by
      exact ContinuousAt.clm_apply (𝕜 := ℝ) (f := fun y => D (joP F) (Z y))
        (g := fun y => (N y,(0:E3))) hp' hd
    have h₂ (i) : ContinuousAt (fun y => D (joP F) (Z y) (N y,0) (b y i) (U y i)) x :=
      (hp₁.clm_apply (hr i)).clm_apply (hu i)
    simp only [joQ,joR,Fin.sum_univ_two]
    exact ((h₁ 0).add (h₁ 1)).add (((h₂ 0).add (h₂ 1)).neg.sub (hh'.clm_apply hd))
  refine hc.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hb'] with y hy hy'
  exact band_moment_potential_local hs hy hy'.1 hh (hf y hy)
    (he y hy).1 (he y hy).2 hy'.2.1 hy'.2.2

theorem band_moment_potential_bound {x : E3} {l J q : ℝ} (hs : embedded_surface S)
    (hx : x ∈ S) (hl : 0 < l)
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν x))
    (h₂ : ‖D (D (Function.uncurry F)) (x,ν x)‖ ≤ J)
    (h₃ : ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,ν x)‖ ≤ J)
    (hell : ∀ v, ⟪ν x,v⟫ = 0 → l*‖v‖^2 ≤ joP F (x,ν x) v v)
    (hq : ∃ e : Fin 2 → E3, Orthonormal ℝ e ∧ (∀ i, ⟪ν x,e i⟫ = 0) ∧ q = Q x e) :
    -(J^2/l+3*J) ≤ q ∧ q ≤ 8*J*(1 + gapBaseCurvature S x^2) := by
  obtain ⟨e,he,_,rfl⟩ := hq
  have ha (i) : ⟪ν x,A x (e i)⟫ = 0 := by
    dsimp only
    obtain ⟨g,hg⟩ := hs x hx
    have hn := gap_local_normal_eventually hg
    have hh := tube_unit_derivative (hn.self_of_nhds.1.differentiableAt one_ne_zero)
      (hn.mono fun _ h => h.2.1)
    rcases tube_local_shape hs hx hg with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h,h',ContinuousLinearMap.comp_apply,hh]
    rw [h,h',neg_apply,inner_neg_left,inner_neg_right,neg_neg,
      ContinuousLinearMap.comp_apply,hh]
  obtain ⟨h₀,h₁⟩ := joQ_bounds hf h₂ h₃ hl hell (norm_gapBaseNormal hs hx) he ha
  have hb (i) : ‖A x (e i)‖^2 ≤ gapBaseCurvature S x^2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h := norm_gapTangentialShape_le S (gapBaseNormal S x) x (e i)
    rw [he.1 i,mul_one] at h
    exact h
  have hJ : 0 ≤ J := (norm_nonneg _).trans h₂
  simp only [Fin.sum_univ_two] at h₀ h₁
  exact ⟨by linarith only [h₀,mul_nonneg hl.le (sq_nonneg ‖A x (e 0)‖),
      mul_nonneg hl.le (sq_nonneg ‖A x (e 1)‖)],
    by linarith only [h₁,hJ,mul_le_mul_of_nonneg_left (hb 0) hJ,
      mul_le_mul_of_nonneg_left (hb 1) hJ]⟩

end RemovableSingularityLean.Weights
