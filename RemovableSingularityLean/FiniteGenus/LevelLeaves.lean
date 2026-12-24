/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionCoverSphere
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
public import RemovableSingularityLean.RemovalCriteria.SlideGraph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The level function of a centered comparison graph

§3. The height W already includes the moving
horizontal projection. Take its spatial derivative at fixed parameter.
Restrict that derivative to obtain the two derivatives of the defining
function needed in the sliding argument.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus
open RemovalCriteria

local notation "B" => ball (0 : E3) (1 / 4)
local notation "I" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "J" => Ioo (-(1 / 2 : ℝ)) (1 / 2)
local notation "P" => (E3 × E3) × ℝ

/-- The spatial differential includes the horizontal projection. -/
@[expose] noncomputable def diskSpatial (W : P → ℝ) (q : P) : E3 →L[ℝ] ℝ :=
  fderiv ℝ (fun y => W ((y, q.1.2), q.2)) q.1.1

@[expose] noncomputable def diskLeaf (W : P → ℝ) (d : E3) (s : ℝ) (x : E3) : ℝ :=
  ⟪d, x⟫ - W ((x, d), s)

variable {W : P → ℝ} {d x : E3} {s : ℝ} {η : ℝ}

private theorem leaf_spatial
    (hc : ContDiffAt ℝ 1 W ((x, d), s)) :
    fderiv ℝ (diskLeaf W d s) x = toDual ℝ E3 d - diskSpatial W ((x, d), s) := by
  have h := (hc.differentiableAt one_ne_zero).comp x (f := fun y => ((y, d), s))
    ((differentiableAt_id.prodMk (differentiableAt_const d)).prodMk (differentiableAt_const s))
  exact ((toDual ℝ E3 d).hasFDerivAt.fun_sub h.hasFDerivAt).fderiv

theorem leaf_label_regular (hc : ContDiffAt ℝ 1 W ((x, d), s))
    (hg : ContDiffAt ℝ 1 (diskSpatial W) ((x, d), s))
    (hp : 1 / 2 ≤ fderiv ℝ W ((x, d), s) (0, 1)) :
    let L := fun z : E3 × ℝ => diskLeaf W d z.2 z.1
    ContDiffAt ℝ 1 L (x, s) ∧ fderiv ℝ L (x, s) (0, 1) < 0 ∧
    DifferentiableAt ℝ (fun z : E3 × ℝ => fderiv ℝ (diskLeaf W d z.2) z.1) (x, s) := by
  let i := fun z : E3 × ℝ => ((z.1, d), z.2)
  have hi : ContDiffAt ℝ 1 i (x,s) :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  have h := hc.comp (f := i) (x,s) hi
  have h' : ContDiffAt ℝ 1 (fun z : E3 × ℝ => ⟪d,z.1⟫) (x,s) := (toDual ℝ E3 d).contDiff.contDiffAt.comp (x,s) (f := Prod.fst) contDiffAt_fst
  refine ⟨h'.sub h, ?_, ?_⟩
  · have hi' := (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,s))).prodMk (hasFDerivAt_const d (x,s))
    have h₁ := (toDual ℝ E3 d).hasFDerivAt.comp (x,s) hasFDerivAt_fst
    have h₂ := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp (x,s)
      (f := i) (hi'.prodMk hasFDerivAt_snd)
    change fderiv ℝ (fun z : E3 × ℝ => (toDual ℝ E3 d) z.1 - W (i z)) (x,s) (0,1) < 0
    erw [(h₁.fun_sub h₂).fderiv]
    change (toDual ℝ E3 d) 0 - fderiv ℝ W ((x,d),s) (0,1) < 0
    rw [map_zero]
    linarith
  · have hD := ((hg.comp (x,s) (f := i) hi).differentiableAt one_ne_zero)
    apply (differentiableAt_const (c := toDual ℝ E3 d) |>.sub hD).congr_of_eventuallyEq
    filter_upwards [hi.continuousAt.eventually (hc.eventually (by norm_num))] with z hz
    exact leaf_spatial hz

theorem leaf_label_bounds (hd : ‖d‖ = 1) (hx : x ∈ B)
    (hc : ∀ s ∈ I, ContDiffAt ℝ 1 W ((x,d),s) ∧
      1 / 2 ≤ fderiv ℝ W ((x,d),s) (0,1) ∧ |W ((x,d),s) - s| < 1 / 4) :
    AntitoneOn (fun s => diskLeaf W d s x) I ∧
    (∀ s ∈ J, deriv (fun c => diskLeaf W d c x) s ≤ -(1 / 2 : ℝ)) ∧
    diskLeaf W d (1 / 2) x < 0 ∧ 0 < diskLeaf W d (-(1 / 2)) x := by
  have hh (s) (hs : s ∈ I) : HasDerivAt (fun c => diskLeaf W d c x)
      (0 - fderiv ℝ W ((x,d),s) (0,1)) s :=
    (hasDerivAt_const s ⟪d,x⟫).fun_sub
      (((hc s hs).1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s (x,d)).prodMk (hasDerivAt_id s)))
  have hb (s) (hs : s ∈ J) : deriv (fun c => diskLeaf W d c x) s ≤ -(1 / 2 : ℝ) := by
    rw [(hh s (Ioo_subset_Icc_self hs)).deriv, zero_sub]
    exact neg_le_neg (hc _ (Ioo_subset_Icc_self hs)).2.1
  refine ⟨antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun s hs => (hh s hs).continuousAt.continuousWithinAt) ?_ ?_, hb, ?_⟩
  · exact fun t ht => (hh t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun s hs => (hb s hs).trans (by norm_num)
  · have h := abs_real_inner_le_norm d x
    rw [hd, one_mul] at h
    have h₁ := abs_lt.mp (h.trans_lt (mem_ball_zero_iff.mp hx))
    have h₂ := abs_lt.mp (hc (1/2) (by constructor <;> norm_num)).2.2
    have h₃ := abs_lt.mp (hc (-(1/2)) (by constructor <;> norm_num)).2.2
    unfold diskLeaf
    constructor <;> linarith

/-- Quantitative estimates for a single graph, before applying the
stationary equation. The projected point remains in the coefficient
window for all labels in the interval. -/
theorem leaf_graph_bounds (hd : ‖d‖ = 1) (hx : x ∈ B) (hs : s ∈ I)
    (hc : ContDiffAt ℝ 1 W ((x,d),s)) (hb : |W ((x,d),s) - s| < 1 / 4)
    (hη : η ≤ 1 / 8) (hg : ContDiffAt ℝ 1 (diskSpatial W) ((x,d),s))
    (h₁ : ‖diskSpatial W ((x,d),s)‖ < η)
    (h₂ : ‖fderiv ℝ (diskSpatial W) ((x,d),s)‖ < η)
    (hw : ContDiffAt ℝ 2 (fun y => W ((y,d),s)) x) :
    ContDiffAt ℝ 2 (diskLeaf W d s) x ∧ ‖fderiv ℝ (diskLeaf W d s) x‖ ≤ 2 ∧
      ‖fderiv ℝ (fderiv ℝ (diskLeaf W d s)) x‖ ≤ η ∧
      ‖leafPoint (diskLeaf W d s) d x‖ ≤ 3 := by
  refine ⟨(toDual ℝ E3 d).contDiff.contDiffAt.sub hw, ?_, ?_, ?_⟩
  · rw [leaf_spatial hc]
    apply (norm_sub_le _ _).trans
    rw [LinearIsometryEquiv.norm_map, hd]
    linarith
  · let i := fun y : E3 => ((y,d),s)
    have hi := ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const d x)).prodMk
      (hasFDerivAt_const s x)
    have he : fderiv ℝ (diskLeaf W d s) =ᶠ[𝓝 x]
        fun y => toDual ℝ E3 d - diskSpatial W (i y) := by
      filter_upwards [hi.continuousAt.eventually (hc.eventually (by norm_num))] with y hy
      exact leaf_spatial hy
    have hh := (hg.differentiableAt one_ne_zero).hasFDerivAt.comp x (f := i) hi
    rw [he.fderiv_eq]
    erw [((hasFDerivAt_const (toDual ℝ E3 d) x).fun_sub hh).fderiv, zero_sub]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm ((norm_nonneg (diskSpatial W ((x,d),s))).trans h₁.le) fun v hv => ?_
    change ‖-(fderiv ℝ (diskSpatial W) ((x,d),s) ((v,0),0))‖ ≤ η
    rw [norm_neg]
    apply ((fderiv ℝ (diskSpatial W) ((x,d),s)).le_opNorm _).trans
    simp only [Prod.norm_def, norm_zero, hv, max_eq_left zero_le_one, mul_one]
    exact h₂.le
  · apply (norm_add_le _ _).trans
    rw [norm_smul, hd, mul_one, norm_neg, Real.norm_eq_abs]
    have h := abs_real_inner_le_norm d x
    rw [hd, one_mul] at h
    have ha := mem_ball_zero_iff.mp hx
    unfold diskLeaf
    rw [abs_le] at h
    obtain ⟨hl, hu⟩ := abs_lt.mp hb
    rw [← le_sub_iff_add_le', abs_le]
    constructor <;> linarith [hs.1, hs.2]

end RemovableSingularityLean.FiniteGenus
