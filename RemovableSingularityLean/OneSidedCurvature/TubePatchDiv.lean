/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.PatchEquation
public import RemovableSingularityLean.RemovalCriteria.StrongEquation
import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.NormNum

/-!
# Ambient divergence on the reference surface

§4. Apply the Cahn–Hoffman equation on the rescaled
stationary patch. The unit normal is pulled back without a scaling
factor, while the ambient divergence gains one factor of the radius.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry FiniteGenus RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff Manifold

local notation "B" => ball (0 : E3) 1
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {F : E3 → E3 → ℝ} {S U : Set E3} {l : ℝ} {x : E3}
    (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (y,z))

include hl hb hh hf in
theorem tube_patch_div {f : E3 → ℝ}
    (hs : embedded_surface S) (ho : IsOpen U) (hstat : stationary F S U)
    (hx : x ∈ S) (hu : x ∈ U) (hxB : x ∈ B) (hg : defines_surface_at 2 f S x) :
    ambientDiv (cahnHoffman F (leafNormal f)) x = 0 := by
  obtain ⟨r,hr,hb',hh',hf',hs',ht'⟩ :=
    patch_stationary_dilation hb hh hf hs ho (hstat.mono sdiff_subset) hu hxB
  let A := fun y : E3 => x + r • y
  let G := fun y z => F (A y) z
  let N := gapLocalNormal f ∘ A
  have ha (y) : ContDiffAt ℝ 2 A y := contDiffAt_const.add (contDiffAt_id.const_smul r)
  have he : A 0 = x := by simp [A]
  have h₀ : (0 : E3) ∈ A ⁻¹' S := show A 0 ∈ S from he.symm ▸ hx
  obtain ⟨n,φ,hchart⟩ := exists_normal_chart hs' h₀
  have ht : Tendsto A (𝓝 0) (𝓝 x) := he ▸ (ha 0).continuousAt
  have hn : ∀ᶠ y in 𝓝 (0 : E3),
      ContDiffAt ℝ 1 N y ∧ euclideanUnitNormal (A ⁻¹' S) y (N y) := by
    filter_upwards [ht.eventually (gap_local_normal_eventually hg)] with y hy
    obtain ⟨hc,hn,hg',hp⟩ := hy
    have hg₀ : ContDiffAt ℝ 2 f (A y) := hg'.1.contDiffAt
    have hk (v) (hv : fderiv ℝ (f ∘ A) y v = 0) : fderiv ℝ f (A y) v = 0 := by
      have hd : HasFDerivAt A (r • ContinuousLinearMap.id ℝ E3) y :=
        ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).const_add x
      rw [((hg₀.differentiableAt (by decide)).hasFDerivAt.comp y hd).fderiv,
        ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
        map_smul,smul_eq_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_left hr.ne'
    refine ⟨hc.comp y ((ha y).of_le (by decide)),hn,f ∘ A,?_,fun v hv => (hp v).mp (hk v hv)⟩
    refine ⟨((hg₀.comp y (ha y)).of_le (by decide)).contMDiffAt,?_,
      (ha y).continuousAt.eventually hg'.2.2⟩
    intro hz
    apply hg'.2.1
    rw [mfderiv_eq_fderiv] at hz ⊢
    ext v
    exact hk v (DFunLike.congr_fun hz v)
  have hd : ambientDiv (cahnHoffman G N) 0 = 0 :=
    cahnHoffman_div_eq_zero hl hb' hh' hf' hs' ht' hchart (mem_ball_self one_pos) hn
  let Y := cahnHoffman F (leafNormal f)
  have hd' : fderiv ℝ (cahnHoffman G N) 0 = r • fderiv ℝ Y x := by
    change fderiv ℝ (fun y => Y (x + r • y)) 0 = _
    rw [fderiv_comp_smul (f := fun z => Y (x + z)),smul_zero,
      fderiv_comp_add_left,add_zero]
  rw [ambientDiv,hd'] at hd
  simp only [smul_apply,real_inner_smul_right,← Finset.mul_sum] at hd
  exact (mul_eq_zero.mp hd).resolve_left hr.ne'

end RemovableSingularityLean.OneSidedCurvature
