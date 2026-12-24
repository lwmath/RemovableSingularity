/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightFromTilt
public import RemovableSingularityLean.OneSidedCurvature.WeightTilt
public import RemovableSingularityLean.OneSidedCurvature.WeightTiltDefect
public import RemovableSingularityLean.OneSidedCurvature.WeightDefect
public import RemovableSingularityLean.OneSidedCurvature.WeightReference
import RemovableSingularityLean.OneSidedCurvature.WeightCombine
import RemovableSingularityLean.OneSidedCurvature.WeightVariation
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Positivity

/-!
# Weighted estimates in the one-sided tube from the two margin inequalities

§4. Use the actual graph height and
tilt on the positive side. Fix a width and split it equally between
the cutoff and the tilt iteration. Iterate within the quarter ball while retaining the
weighted area and properness on the original open set.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria MeasureTheory
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "B" => ball (0 : E3) 1
local notation "O" => ball (0 : E3) (1 / 4)

theorem weight_tube_of_margins {l : ℝ} (hl : 0 < l)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioo 0 η₀, ∀ {p d c b a₀ θ r : ℝ},
      0 < p → 0 < d → 0 ≤ c → 0 < a₀ → 0 ≤ b → (1 + c) * θ ≤ 1 / 16 →
      0 < r → ∃ C A a : ℝ, 0 < C ∧ 0 < A ∧ 0 < a ∧
      ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
      tubeChordBounds F J₀ →
      ∀ {K U : Set E3}, IsCompact K → IsOpen U → cthickening r K ⊆ U ∩ O →
      U ⊆ closedBall 0 (1 / 2) →
        ∀ {S : Set E3} {e : E3} {w : E3 → ℝ} {τ : ℝ},
          let μ := surfaceMeasure E3
          let h := graphHeight e w
          let H := fun x => h x + τ
          let f := tubeTilt S e w
          let D := tubeDefect S (leafNormal h) (tubeReference e w)
          let s := 2 + η
          let V := U ∩ {x | 0 < h x}
          let I := fun x => H x ^ (-p) * (f x / H x) ^ s
          let J := fun x => I x + H x ^ (-(p + η)) * D x ^ 2
          let T₄ := fun x => H x ^ (-(p + η) - 2) * f x ^ 4
          let M := ∫⁻ x in S ∩ U, E (H x ^ (-p)) ∂μ
          0 < τ → ‖e‖ = 1 →
          (∀ x ∈ U, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e)) →
          (∀ x ∈ U, ‖fderiv ℝ w (x - ⟪e,x⟫ • e)‖ ≤ 1) →
          embedded_surface S → proper_in S V → (∀ x ∈ closure S ∩ U, h x ≠ 0) →
          stationary F S V → stable F S V →
          (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
            ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
              ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
          (∀ {V₁ V₂ : Set E3} {r : ℝ}, IsOpen V₁ → IsOpen V₂ →
            IsCompact (closure V₁) → IsCompact (closure V₂) → closure V₂ ⊆ U ∩ O →
            r ∈ Ioc (0 : ℝ) 1 → cthickening r V₁ ⊆ V₂ →
            (∫⁻ y in S ∩ V₁, E (J y) ∂μ) ≤
              E c * (∫⁻ y in S ∩ V₂, E (T₄ y) ∂μ) +
              E θ * (∫⁻ y in S ∩ V₂, E (I y) ∂μ) + E (a₀ / r ^ 3) * M ∧
            (∫⁻ y in S ∩ V₁, E (T₄ y) ∂μ) ≤
              E θ * (∫⁻ y in S ∩ V₂, E (J y) ∂μ) + E (b / r ^ 3) * M) →
          (∫⁻ x in S ∩ K, E (H x ^ (-p) *
            ((f x / H x) ^ s + gapBaseCurvature S x ^ s + H x ^ (-η) * D x ^ 2)) ∂μ) ≤
              E C * M ∧
          ∀ t ∈ Ioc 0 a,
            (∫⁻ x in {x ∈ S ∩ K | cappedRadius S d x < t}, E (H x ^ (-p)) ∂μ) ≤
              E (A * t ^ s) * M := by
  obtain ⟨η₀,h₀,h₁,h⟩ := weight_from_tilt hl hJ₀
  refine ⟨η₀,h₀,h₁,?_⟩
  intro η hη p d c b a₀ θ r hp hd hc ha₀ hb' hsmall hr
  have hr' := half_pos hr
  obtain ⟨C,A,a,hC,hA,ha,hwidth⟩ := h η hη hp hd hr'
  obtain ⟨L,hL,hest⟩ := weight_tilt_defect_width p hη.1 hc ha₀ hb' hsmall hr'
  refine ⟨L + C * (L + 1),A * (L + 1),a,by positivity,by positivity,ha,?_⟩
  intro F hb hh hf hell hjoint
    K U hk ho hku hu
  obtain ⟨T,hT,hkt,ht,hwt⟩ := hwidth hb hh hf hell hjoint hk ho ((cthickening_mono (half_le_self hr.le) K).trans hku) hu
  have ht' : cthickening (r/2) T ⊆ U ∩ O := by
    refine (cthickening_subset_of_subset _ ht).trans
      ((cthickening_cthickening_subset hr'.le hr'.le K).trans ?_)
    rwa [add_halves]
  intro S e w τ μ h H f D s V I J T₄ M hτ he hw hl' hs hp' hmiss hstat hstable hor hpair
  have hch : ContinuousOn h U := fun x hx =>
    (graphHeight_jet_bounds he (hw x hx) (hl' x hx) le_rfl).1.continuousAt.continuousWithinAt
  obtain ⟨hpr,hstat',hstable'⟩ := weight_lower_face ho hch hp' hmiss hstat hstable
  have hH (x) (hx : x ∈ S) : 0 < H x := add_pos (hp'.1 hx).2 hτ
  obtain ⟨hcf,hf',hreg,hgrad⟩ := weight_tilt hs he
    (fun x hx => hw x (hpr.1 hx)) (fun x hx => hl' x (hpr.1 hx)) τ
  have hcont : ContinuousOn H S := fun x hx => (hreg x hx).continuousAt.continuousWithinAt
  have hD := weight_defect_compact (leafNormal h) hs hpr.1 (weight_reference he hw hl')
  have hJ : (∫⁻ x in S ∩ T, E (J x) ∂μ) ≤ E L * M :=
    hest hT (ho.inter isOpen_ball) ht' hs hpr inter_subset_left hH hcont hcf hD hpair
  have hi : (∫⁻ x in S ∩ T, E (I x) ∂μ) ≤ E L * M := by
    refine le_trans ?_ hJ
    refine setLIntegral_mono' ((measurableSet_gap_surface hs).inter hT.measurableSet) ?_
    intro x hx
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg (hH x hx.1).le _) (sq_nonneg _)))
  have hr : (∫⁻ x in S ∩ T, E (I x) ∂μ) + M ≤ E (L + 1) * M := by
    rw [ENNReal.ofReal_add hL.le zero_le_one,ENNReal.ofReal_one,add_mul,one_mul]
    exact add_le_add_left hi _
  obtain ⟨hcurv,htail⟩ := hwt hs hpr hstat' hstable' hor hH hreg hgrad
  constructor
  · refine (weight_combine (f := f) (D := D) (p := p) hs hk hH hcont hη.1).trans ?_
    have hjk := (lintegral_mono_set (inter_subset_inter_right S hkt)).trans hJ
    refine (add_le_add hjk (hcurv.trans (mul_le_mul_right hr _))).trans_eq ?_
    rw [ENNReal.ofReal_add hL.le (by positivity : 0 ≤ C * (L + 1)),
      ENNReal.ofReal_mul hC.le,add_mul,mul_assoc]
  intro t ht'
  refine ((htail t ht').trans (mul_le_mul_right hr _)).trans_eq ?_
  rw [mul_right_comm A (L + 1),ENNReal.ofReal_mul (mul_nonneg hA.le
    (Real.rpow_nonneg ht'.1.le s)),mul_assoc]

end RemovableSingularityLean.OneSidedCurvature
