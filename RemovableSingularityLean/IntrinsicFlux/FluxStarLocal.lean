/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPeakIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The moving curvature supremum and local squared curvature

§5. For every b at most one quarter we can use the
same estimate on the ball of radius b s for all moving radii up to
b s / 2. Choose a point above half the supremum, without assuming
the supremum is attained. The bound is still unweighted.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => intrinsicEDist

local notation "U" => ball (0 : E3) 1
open MeasureTheory
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem flux_star_local {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S V K P : Set E3} {H d k : ℝ}
      {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ},
    embedded_surface S → FluxPatchStationary F S → K ⊆ ball (0:E3) (1/4) →
    d ≤ 1 / 8 → FluxTurnSelection S V K H d k P A T →
    ∀ x ∈ S ∩ V, ∀ b ∈ Ioc (0:ℝ) (1/4), ∀ u ∈ Ioc (0:ℝ) (b/2),
    let s := fluxRadius S P d k
    let M := fluxCurvatureStar S s u x
    M ≤ 4 ∨ E (B * (b * s x * M)^2) ≤
      ∫⁻ y in {y ∈ S | D S x y < E (b * s x)}, E (gapBaseCurvature S y ^ 2) ∂μ := by
  obtain ⟨B,hB,hpeak⟩ := flux_peak_integral hl hb hh hf hell
  refine ⟨B/16,by positivity,?_⟩
  intro S V K P H d k A T hs hstat hK hd hsel x hx b hb' u hu s M
  by_cases hsmall : M ≤ 4
  · exact Or.inl hsmall
  right
  have hM := lt_of_not_ge hsmall
  obtain ⟨_,_,_,_,_,_,hbnd,_,_,hrad,_⟩ := hsel
  obtain ⟨hpos,_,_,hc,hsub,hcurv,_⟩ := (hrad b hb').2 x hx
  have hr : 0 < b * s x := hpos
  have hsx := pos_of_mul_pos_right hr hb'.1.le
  let t := b * s x / 2
  have ht : 0 < t := half_pos hr
  have ht' : t ≤ 1 / 8 := by
    have hcap : s x < 2*d := (hbnd x hx).2.2.2.2
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hb'.2 hsx.le,hcap,hd,hsx]
  have hne : (gapBaseCurvature S '' {p ∈ S | D S x p < E (u * s x)}).Nonempty :=
    ⟨_,mem_image_of_mem _ (show x ∈ {p ∈ S | D S x p < E (u * s x)} from
      ⟨hx.1,(intrinsicEDist_self hx.1).trans_lt (ENNReal.ofReal_pos.mpr (mul_pos hu.1 hsx))⟩)⟩
  obtain ⟨p,hp,hxp,hq⟩ : ∃ p ∈ S, D S x p < E (u * s x) ∧ M/2 < gapBaseCurvature S p := by
    by_contra! h
    have hm : M ≤ M/2 := csSup_le hne (by
      rintro _ ⟨p,⟨hp,hp'⟩,rfl⟩
      exact h p hp hp')
    linarith only [hm,hM]
  have hnear : D S x p < E t := hxp.trans_le (ENNReal.ofReal_le_ofReal (by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hu.2 hsx.le]))
  have hball : {y ∈ S | D S p y < E t} ⊆ {y ∈ S | D S x y < E (b * s x)} := by
    intro y hy
    refine ⟨hy.1,(intrinsicEDist_triangle S x p y).trans_lt ?_⟩
    rw [show b * s x = t+t from (add_halves _).symm,ENNReal.ofReal_add ht.le ht.le]
    exact ENNReal.add_lt_add hnear hy.2
  have hp' := (hsub (subset_closure (hball ⟨hp,(intrinsicEDist_self hp).trans_lt
    (ENNReal.ofReal_pos.mpr ht)⟩))).2
  have hcost := hpeak hs hstat hp (mem_ball_zero_iff.mp (hK hp')) ht ht' hc
    (hsub.trans inter_subset_left) (fun y hy hy' => by
      have hw := hball (show y ∈ {y ∈ S | D S p y < E t} from ⟨hy,hy'⟩)
      exact ⟨subset_closure hw,(mul_le_mul_of_nonneg_right (half_le_self hr.le)
        (gapBaseCurvature_nonneg S y)).trans (hcurv y hy hw.2.le)⟩)
    (by linarith only [hq,hM])
  refine le_trans ?_ (hcost.trans (lintegral_mono_set hball))
  apply ENNReal.ofReal_le_ofReal
  rw [show B/16 * (b * s x * M)^2 = B * (t * (M/2))^2 by unfold t; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg ht.le (by linarith only [hM])) (mul_le_mul_of_nonneg_left hq.le ht.le) 2) hB.le

end RemovableSingularityLean.IntrinsicFlux
