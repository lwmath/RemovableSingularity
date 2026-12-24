/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubePatchDiv
public import RemovableSingularityLean.OneSidedCurvature.TubeWeakDiv
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# Cancellation on the stationary reference graph

§4. The divergence density at the reference normal is
the gradient length times the ambient Cahn–Hoffman divergence.
The latter vanishes on the graph by stationarity there.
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

variable {h : E3 → ℝ}

include hl hb hf in
theorem tube_direction_regular (hx : x ∈ B) (hc : ContDiffAt ℝ 2 h x)
    (hne : gradient h x ≠ 0) :
    let N := leafNormal h
    ContDiffAt ℝ 1 N x ∧
    ContDiffAt ℝ 1 (fun y => ‖gradient h y‖ / F y (N y)) x ∧
    ContDiffAt ℝ 1 (tubeDirection F h) x := by
  intro N
  have hd := jo_grad_contdiff hc
  have hN : ContDiffAt ℝ 1 N x :=
    ((hd.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hd
  have hu : ‖N x‖ = 1 := NormedSpace.norm_normalize hne
  have hG := hf x hx (N x) (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  have hi : ContDiffAt ℝ 1 (fun y => (y,N y)) x := contDiffAt_id.prodMk hN
  have hv := (hG.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp (f := fun y => (y,N y)) x hi
  have hq : ContDiffAt ℝ 1 (fun y => ‖gradient h y‖ / F y (N y)) x :=
    (hd.norm ℝ hne).div hv (hl.trans_le (hb x hx _ hu)).ne'
  have ha : ContDiffAt ℝ 2 (Function.uncurry (fun p : E3 × E3 => F p.1)) ((x,N x),N x) :=
    hG.comp (f := fun z : (E3 × E3) × E3 => (z.1.1,z.2)) ((x,N x),N x)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hg : ContDiffAt ℝ 1 (fun p : E3 × E3 => gradient (F p.1) p.2) (x,N x) :=
    (toDual ℝ E3).symm.contDiff.contDiffAt.comp _
      (ha.fderiv contDiffAt_snd (by norm_num))
  have hc' := hg.comp (f := fun y => (y,N y)) x hi
  exact ⟨hN,hq,hq.smul hc'⟩

include hl hb hh hf in
theorem tube_direction_reference (hx : x ∈ B) (hc : ContDiffAt ℝ 2 h x)
    (hne : gradient h x ≠ 0) :
    firstVariationDensity F (tubeDirection F h) x (leafNormal h x) =
      ‖gradient h x‖ * ambientDiv (cahnHoffman F (leafNormal h)) x := by
  obtain ⟨hN,hq,_⟩ := tube_direction_regular hl hb hf hx hc hne
  have hn : ‖leafNormal h x‖ = 1 := NormedSpace.norm_normalize hne
  have hG := hf x hx _ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have he := firstVariationDensity_cahnHoffman
    ((isOpen_ball.eventually_mem hx).mono hh) hG hN (hq.differentiableAt one_ne_zero)
  exact he.trans (by
    rw [← mul_assoc,div_mul_cancel₀ _ (hl.trans_le (hb x hx _ hn)).ne'])

private theorem tube_regular_level (ho : IsOpen U) (hu : x ∈ U)
    (hc : ContDiffAt ℝ 2 h x) (hne : gradient h x ≠ 0) :
    defines_surface_at 2 h {y ∈ U | h y = 0} x := by
  refine ⟨hc.contMDiffAt,?_,?_⟩
  · intro hz
    rw [mfderiv_eq_fderiv] at hz
    have hd : fderiv ℝ h x = 0 := by ext v; exact DFunLike.congr_fun hz v
    exact hne (by rw [gradient,hd,map_zero])
  filter_upwards [ho.mem_nhds hu] with y hy
  exact and_iff_right hy

include hl hb hh hf in
theorem tube_reference_zero {w : E3 → ℝ} {e : E3} (ho : IsOpen U)
    (he : ‖e‖ = 1) (hw : ∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e))
    (hd : ∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) :
    let h := graphHeight e w
    stationary F {y ∈ U | h y = 0} U → x ∈ U → x ∈ B → h x = 0 →
    ambientDiv (cahnHoffman F (leafNormal h)) x = 0 ∧
      firstVariationDensity F (tubeDirection F h) x (leafNormal h x) = 0 := by
  intro h hstat hu hx hz
  have hc (y) (hy : y ∈ U) : ContDiffAt ℝ 2 h y :=
    (graphHeight_jet_bounds he (hw y hy) (hd y hy) le_rfl).1
  have hn (y) (hy : y ∈ U) : gradient h y ≠ 0 := by
    have H : ⟪gradient h y,e⟫ = 1 := by
      rw [inner_gradient_left,leaf_axial_derivative (graphHeight_translate he w)
        ((hc y hy).differentiableAt (by decide))]
    exact fun h => zero_ne_one (by rwa [h,inner_zero_left] at H)
  have hs : embedded_surface {y ∈ U | h y = 0} :=
    fun y hy => ⟨h,tube_regular_level ho hy.1 (hc y hy.1) (hn y hy.1)⟩
  have H := tube_patch_div hl hb hh hf hs ho hstat ⟨hu,hz⟩ hu hx
    (tube_regular_level ho hu (hc x hu) (hn x hu))
  exact ⟨H,by rw [tube_direction_reference hl hb hh hf hx (hc x hu) (hn x hu),H,mul_zero]⟩

end RemovableSingularityLean.OneSidedCurvature
