/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeIIntegral
import RemovableSingularityLean.OneSidedCurvature.TubeIPower
import RemovableSingularityLean.OneSidedCurvature.TubeMarginCutoff
import RemovableSingularityLean.OneSidedCurvature.TubeLogLocal
import RemovableSingularityLean.OneSidedCurvature.TubeTiltLip
import RemovableSingularityLean.OneSidedCurvature.WeightTilt
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Positivity

/-!
# The direct estimate for the weighted tilt integral

§4. The estimate for I only uses stationarity.
The Q estimate on the outer margin will use stability.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}
open scoped ENNReal
local notation "E" => ENNReal.ofReal


theorem tube_i {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₁ : ℝ} (hJ₁ : 0 < J₁) {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ {θ : ℝ}, 0 < θ → ∃ A : ℝ, 0 < A ∧
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₁ →
    ∀ {η τ : ℝ} {S U : Set E3} {e : E3} {w : E3 → ℝ},
      let h := graphHeight e w
      let H := fun x => h x + τ
      let f := tubeTilt S e w
      let d := tubeDefect S (leafNormal h) (tubeReference e w)
      let I := fun x => H x ^ (-p) * (f x / H x) ^ (2 + η)
      let T := fun x => H x ^ (-(p + η) - 2) * f x ^ 4
      η ∈ Ioo (0 : ℝ) 1 → 0 < τ → (∀ x ∈ S, 0 ≤ h x ∧ H x ≤ 1) →
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) →
      ∀ {V₁ V₂ : Set E3} {r : ℝ}, IsOpen V₁ → IsOpen V₂ →
      IsCompact (closure V₁) → IsCompact (closure V₂) → closure V₂ ⊆ U →
      r ∈ Ioc (0 : ℝ) 1 → cthickening r V₁ ⊆ V₂ →
      (∫⁻ y in S ∩ V₁, E (I y) ∂μ) ≤
        E c * ((∫⁻ y in S ∩ V₂, E (H y ^ (-(p + η)) * d y ^ 2) ∂μ) +
          (∫⁻ y in S ∩ V₂, E (T y) ∂μ)) +
        E θ * (∫⁻ y in S ∩ V₂, E (I y) ∂μ) +
        E (A / r ^ 3) * (∫⁻ y in S ∩ U, E (H y ^ (-p)) ∂μ) := by
  obtain ⟨c,C,hc,hC,henergy⟩ := tube_weight_energy hΛ hl hL hJ₁ hp
  obtain ⟨K,hK,hlocal⟩ := tube_log_local_uniform hl hL hJ₁
  obtain ⟨R,_,hcut⟩ := tube_margin_cutoff
  obtain ⟨B₀,a,hB,_,hpow⟩ := tube_i_power (L := R) hl hK hc hC
  refine ⟨B₀,hB,?_⟩
  intro θ hθ
  obtain ⟨A,hA,hcomp⟩ := hpow hθ
  refine ⟨A,hA,?_⟩
  intro F hb hh hf hell hjoint
    η τ S U e w h H f d I T hη hτ hH ho hu he hw hd hm href hs hpr hstat hor hfoot
    V₁ V₂ r ho₁ ho₂ hk₁ hk₂ hv hr hth
  have hsub : V₂ ⊆ U := subset_closure.trans hv
  obtain ⟨χ,hχ,hkχ,htχ,hn,h₁,hl'⟩ := hcut hk₁ hr.1
    (by rwa [cthickening_closure] : cthickening r (closure V₁) ⊆ V₂)
  obtain ⟨hk,hlip,hgrad⟩ := tube_i_cutoff hs hpr hsub hχ hkχ htχ hl'
  obtain ⟨N,hN,hn'⟩ := hor V₂ ho₂ hk₂ hv
  obtain ⟨J,hJ,hz,hj⟩ := henergy hb hh hf hell hjoint ho hu he hw hd hm href hs hstat hpr.1 hfoot hη hτ hH
    ho₂ hk₂ hv hN hn' hk hlip
  obtain ⟨hcf,hf',hreg,_⟩ := weight_tilt hs he
    (fun x hx => hw x (hpr.1 hx)) (fun x hx => hd x (hpr.1 hx)) τ
  have hpos (x) (hx : x ∈ S) : 0 < H x := add_pos_of_nonneg_of_pos (hH x hx).1 hτ
  have hcont : ContinuousOn H S := fun x hx => (hreg x hx).continuousAt.continuousWithinAt
  obtain ⟨hi,ht,hp'⟩ := tube_i_cont hη.1 p hpos hcont hcf
  have hmeas := measurableSet_gap_surface hs
  have hM := hmeas.inter ho₂.measurableSet
  have hnn (x) (hx : x ∈ S ∩ V₂) : 0 ≤ I x :=
    mul_nonneg (Real.rpow_nonneg (hpos x hx.1).le _)
      (Real.rpow_nonneg (div_nonneg (hf' x hx.1).1 (hpos x hx.1).le) _)
  have hr' := hr.1
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right
    (lintegral_mono_set (inter_subset_inter_right S hsub)) _))
  refine tube_i_integral (k := a) hM (hmeas.inter ho₁.measurableSet)
    (inter_subset_inter_right S ((self_subset_cthickening V₁).trans hth))
    (fun x hx => h₁ x (subset_closure hx.2)) (ht.mono inter_subset_left)
    (hi.mono inter_subset_left) (hp'.mono inter_subset_left) hB.le hθ.le (by positivity)
    hnn hJ hz ?_
  filter_upwards [ae_restrict_mem hM,hj] with x hx hj'
  obtain ⟨g,hg,hgN⟩ := tube_tilt_orient hs ho₂ hN hn' x hx
  obtain ⟨_,hlo,hhi,_⟩ := hlocal hh hf hell hjoint (τ := τ) ho hu he hw hd hm hs hpr.1 hx.1 hg (hpos x hx.1)
  have heq : tubeLogSquare F e w (leafNormal g) τ x = tubeLogSquare F e w N τ x := by
    simp only [tubeLogSquare,hgN.self_of_nhdsWithin hx.1]
  rw [heq] at hlo hhi
  exact hcomp (p := p) (d := d x) hη (hf' x hx.1) ⟨hpos x hx.1,(hH x hx.1).2⟩
    hlo hhi hr (hn x) ⟨norm_nonneg _,hgrad x hx.1⟩ hj'


end RemovableSingularityLean.OneSidedCurvature
