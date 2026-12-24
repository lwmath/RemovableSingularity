/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideContact
public import RemovableSingularityLean.RemovalCriteria.SlideGraph
public import RemovableSingularityLean.RemovalCriteria.SlideMaximum
public import RemovableSingularityLean.FiniteGenus.Levels
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sliding stationary comparison disks on an embedded surface

§3. Use the actual graph equation and the small
disk estimates of compdisc. The dilated surface has the form {x | h • x ∈ S}.
The bounds for its labels use stationarity of S in the punctured unit ball.
All constants are chosen before the direction, disk family and piece.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "B" => ball (0 : E) 1
local notation "P₀" => B \ {(0 : E)}
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

variable {S V : Set E} {x y w : E} {G : E → E → ℝ} {D : E → ℝ}
variable {v : ℝ → E → ℝ} {l m h d t : ℝ}

/-- Orthogonal projection to the base plane of the comparison disk. -/
@[expose] noncomputable def diskBase (w x : E) : E :=
  x - ⟪w, x⟫ • w

/-- Only the values of v on the base disk and its planar derivatives
are used. Supply v with its constant extension along vertical lines for
the two bounds on ambient derivatives. -/
@[expose] def comparisonDisks (G : E → E → ℝ) (w : E) (v : ℝ → E → ℝ) (d : ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (I ×ˢ {y : E | ⟪w, y⟫ = 0 ∧ ‖y‖ ≤ 1}) ∧
  (∀ t ∈ I, ∀ y : E, ⟪w, y⟫ = 0 → ‖y‖ ≤ 1 → |v t y - t| ≤ 1 / 4) ∧
  (∀ t ∈ J, ∀ y : E, ⟪w, y⟫ = 0 → ‖y‖ ≤ 1 →
    1 / 2 ≤ deriv (fun s => v s y) t) ∧
  ∀ t ∈ J, ∀ y : E, ⟪w, y⟫ = 0 → ‖y‖ < 1 →
    ContDiffAt ℝ 2 (v t) y ∧ ‖fderiv ℝ (v t) y‖ ≤ 1 ∧
    ‖fderiv ℝ (fderiv ℝ (v t)) y‖ ≤ d ∧
    graphEquationAt G (graphHeight w (v t)) w (y + v t y • w)

/-- The parameter of the unique disk through x on the closed half cylinder. -/
@[expose] noncomputable def diskLabel (w : E) (v : ℝ → E → ℝ) : E → ℝ :=
  FiniteGenus.graphHeight (fun q => v q.2 (diskBase w q.1)) (fun x => ⟪w, x⟫) (-1) 1

theorem diskBase_orthogonal (hw : ‖w‖ = 1) (x : E) : ⟪w, diskBase w x⟫ = 0 := by
  rw [diskBase, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hw, one_pow, mul_one, sub_self]

theorem diskBase_continuous (w : E) : Continuous (diskBase w) :=
  continuous_id.sub ((innerSL ℝ w).continuous.smul (continuous_const (y := w)))

theorem diskBase_graph (hw : ‖w‖ = 1) (hy : ⟪w, y⟫ = 0) (t : ℝ) :
    diskBase w (y + t • w) = y := by
  rw [diskBase, inner_add_right, hy, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hw, one_pow, mul_one, zero_add, add_sub_cancel_right]

theorem leafPoint_graphHeight (w x : E) (v : E → ℝ) :
    leafPoint (graphHeight w v) w x = diskBase w x + v (diskBase w x) • w := by
  unfold leafPoint graphHeight diskBase
  rw [neg_sub, sub_smul]
  abel

private theorem comparison_endpoints (hw : ‖w‖ = 1) (hv : comparisonDisks G w v d)
    (hy : ‖diskBase w x‖ ≤ 1) (hz : |⟪w, x⟫| ≤ 1 / 2) :
    ⟪w, x⟫ ∈ Ioo (v (-1) (diskBase w x)) (v 1 (diskBase w x)) := by
  have ht := diskBase_orthogonal hw x
  have hl := hv.2.1 (-1) (by constructor <;> norm_num) _ ht hy
  have hu := hv.2.1 1 (by constructor <;> norm_num) _ ht hy
  constructor
  · linarith only [(abs_le.mp hl).2, (abs_le.mp hz).1]
  · linarith only [(abs_le.mp hu).1, (abs_le.mp hz).2]

/-- The parameter belongs to the interior of the allowed window and is
characterized there by the vanishing of the defining function. -/
theorem diskLabel_spec (hw : ‖w‖ = 1) (hv : comparisonDisks G w v d)
    (hy : ‖diskBase w x‖ ≤ 1) (hz : |⟪w, x⟫| ≤ 1 / 2) :
    diskLabel w v x ∈ J ∧ graphHeight w (v (diskLabel w v x)) x = 0 ∧
    ∀ t ∈ I, graphHeight w (v t) x = 0 ↔ diskLabel w v x = t := by
  have ht := diskBase_orthogonal hw x
  have hc : ContinuousOn (fun s => v s (diskBase w x)) I :=
    hv.1.comp (continuous_id.prodMk (continuous_const (y := diskBase w x))).continuousOn
      (fun _ hs => ⟨hs, ht, hy⟩)
  obtain ⟨hm, he, hu⟩ := FiniteGenus.graphHeight_spec
    (V := fun q : E × ℝ => v q.2 (diskBase w q.1)) (z := fun q => ⟪w, q⟫) (q := x)
    (by norm_num : (-1 : ℝ) ≤ 1) hc
    (fun s hs => (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hv.2.2.1 s hs _ ht hy))
    (comparison_endpoints hw hv hy hz)
  refine ⟨hm, sub_eq_zero.mpr he.symm, ?_⟩
  intro t ht'
  exact sub_eq_zero.trans (eq_comm.trans (hu t ht'))

private theorem comparison_cylinder_closed
    (hv : ∀ x ∈ V, ‖diskBase w x‖ < 1 ∧ |⟪w, x⟫| ≤ 1 / 2) :
    ∀ x ∈ closure V, ‖diskBase w x‖ ≤ 1 ∧ |⟪w, x⟫| ≤ 1 / 2 := by
  have hc : IsClosed {x | ‖diskBase w x‖ ≤ 1 ∧ |⟪w, x⟫| ≤ 1 / 2} :=
    (isClosed_le (diskBase_continuous w).norm (continuous_const (y := (1 : ℝ)))).inter
      (isClosed_le (innerSL ℝ w).continuous.abs (continuous_const (y := (1 / 2 : ℝ))))
  have hsub : V ⊆ {x | ‖diskBase w x‖ ≤ 1 ∧ |⟪w, x⟫| ≤ 1 / 2} :=
    fun y hy => ⟨(hv y hy).1.le, (hv y hy).2⟩
  exact fun _ hx => closure_minimal hsub hc hx

private theorem comparison_cylinder_size (hw : ‖w‖ = 1)
    (hy : ‖diskBase w x‖ ≤ 1) (hz : |⟪w, x⟫| ≤ 1 / 2) : ‖x‖ ≤ 2 := by
  have h := norm_le_two_of_cylinder hw hy (hz.trans (by norm_num))
  rwa [diskBase, sub_add_cancel] at h

private theorem comparison_leaf_control (hw : ‖w‖ = 1) (hv : comparisonDisks G w v d)
    (ht : t ∈ J) (hy : ‖diskBase w x‖ < 1) :
    let D := graphHeight w (v t)
    let p := leafPoint D w x
    ContDiffAt ℝ 2 D x ∧ ‖fderiv ℝ D x‖ ≤ 2 ∧ ‖fderiv ℝ (fderiv ℝ D) x‖ ≤ d ∧
    ‖p‖ ≤ 3 ∧ ContDiffAt ℝ 2 D p ∧ D p = 0 ∧ graphEquationAt G D w p := by
  intro D p
  let y := diskBase w x
  have hh := diskBase_orthogonal hw x
  have hp : p = y + v t y • w := leafPoint_graphHeight _ _ _
  have hp' : diskBase w p = y := by rw [hp, diskBase_graph hw hh]
  obtain ⟨hc, hD, hD', he⟩ := hv.2.2.2 _ ht _ hh hy
  obtain ⟨hd, hd', hd''⟩ := graphHeight_jet_bounds hw (x := x) hc hD hD'
  refine ⟨hd, hd', hd'', ?_, ?_, (leafPoint_jet hw (graphHeight_translate hw (v t)) x).1,
    by rw [hp]; exact he⟩
  · have hb := hv.2.1 _ (Ioo_subset_Icc_self ht) _ hh hy.le
    have hu : |v t y| ≤ 5 / 4 := by
      change |v t y - t| ≤ 1 / 4 at hb
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hb).1, (abs_le.mp hb).2, ht.1, ht.2]
    rw [hp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs]
    change ‖y‖ < 1 at hy
    linarith only [hy, hu]
  · have heq : p - ⟪w, p⟫ • w = diskBase w x := hp'
    exact (graphHeight_jet_bounds hw (x := p) (d := d) (w := v t) (heq.symm ▸ hc)
      (by rw [heq]; exact hD) (by rw [heq]; exact hD')).1

private theorem comparison_neg_operator (G : E → E → ℝ) (D : E → ℝ) (y n : E) :
    leafOperator G (-D) y n = -leafOperator G D y n := by
  have he : fderiv ℝ (-D) = -fderiv ℝ D := funext fun _ => fderiv_neg
  simp only [leafOperator, he, fderiv_neg, ambientPair, neg_apply, mul_neg,
    Finset.sum_neg_distrib, neg_add]

private theorem comparison_signed_control
    (hh : ∀ y ∈ B, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z))
    (hpos : 0 < h) (hsmall : h ≤ 1 / 6) (hw : ‖w‖ = 1)
    (hv : comparisonDisks (fun y => G (h • y)) w v d)
    (ht : t ∈ J) (hy : ‖diskBase w x‖ < 1)
    (hD : D = graphHeight w (v t) ∨ D = -graphHeight w (v t)) :
    ∃ a : E, ‖a‖ = 1 ∧ (∀ y : E, ∀ t : ℝ, D (y + t • a) = D y + t) ∧
      ContDiffAt ℝ 2 D x ∧ ‖fderiv ℝ D x‖ ≤ 2 ∧ ‖fderiv ℝ (fderiv ℝ D) x‖ ≤ d ∧
      ‖leafPoint D a x‖ ≤ 3 ∧ ∀ n : E,
      n = leafNormal D (leafPoint D a x) ∨ n = -leafNormal D (leafPoint D a x) →
        leafOperator (fun y => G (h • y)) D (leafPoint D a x) n = 0 := by
  let W := graphHeight w (v t)
  let p := leafPoint W w x
  obtain ⟨hc, hd, hd', hp, hc', hz, he⟩ := comparison_leaf_control hw hv ht hy
  have ht' := graphHeight_translate hw (v t)
  have hB : h • p ∈ B := by
    rw [mem_ball_zero_iff, norm_smul_of_nonneg hpos.le]
    exact (mul_le_mul hsmall hp (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)
  have hh' : ∀ᶠ y in 𝓝 p, ∀ (z : E) (t : ℝ), G (h • y) (t • z) = |t| * G (h • y) z :=
    ((continuous_id.const_smul h).continuousAt.eventually (isOpen_ball.mem_nhds hB)).mono
      (fun _ hy => hh _ hy)
  have hg' (z : E) (hz : z ≠ 0) : ContDiffAt ℝ 2
      (Function.uncurry fun y => G (h • y)) (p, z) :=
    ((hg _ hB z hz).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
      (f := fun q : E × E => (h • q.1, q.2)) (p, z)
      ((contDiffAt_fst.const_smul h).prodMk contDiffAt_snd)
  have hvan (n) (hn : n = leafNormal W p ∨ n = -leafNormal W p) :=
    leafOperator_zero_signed_of_graphEquationAt hh' hg' ht' hc' hz he hn
  change D = W ∨ D = -W at hD
  rcases hD with rfl | rfl
  · exact ⟨w, hw, ht', hc, hd, hd', hp, hvan⟩
  · have heq : leafPoint (-W) (-w) x = p := by
      simp only [p, leafPoint, Pi.neg_apply, neg_neg, smul_neg, neg_smul]
    have hn' : leafNormal (-W) p = -leafNormal W p := by
      unfold leafNormal gradient
      rw [fderiv_neg, map_neg, norm_neg, smul_neg]
    have hdW : fderiv ℝ (-W) = -fderiv ℝ W := funext fun _ => fderiv_neg
    refine ⟨-w, by rw [norm_neg, hw], neg_leaf_translate ht', hc.neg, ?_, ?_, ?_, ?_⟩
    · rw [fderiv_neg, ContinuousLinearMap.opNorm_neg]
      exact hd
    · rw [hdW, fderiv_neg, ContinuousLinearMap.opNorm_neg]
      exact hd'
    · rwa [heq]
    · intro n hn
      rw [heq, hn', neg_neg] at hn
      rw [heq, comparison_neg_operator, hvan _ hn.symm, neg_zero]

private theorem comparison_label_bounds (hw : ‖w‖ = 1) (hv : comparisonDisks G w v d)
    (hx : ∀ x ∈ V, x ≠ 0)
    (hcy : ∀ x ∈ V, ‖diskBase w x‖ < 1 ∧ |⟪w, x⟫| ≤ 1 / 2)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1)
    (htest : ∀ t ∈ J, ∀ x ∈ V, ∀ D : E → ℝ, D = graphHeight w (v t) ∨ D = -graphHeight w (v t) →
      ∀ ε : ℝ, 0 < ε → D x + ε * (‖x‖ / 2) ^ τ = 0 →
      ¬IsMaxOn (fun y => D y + ε * (‖y‖ / 2) ^ τ) (closure V) x)
    (p : E) (hp : p ∈ closure V) :
    let A := (closure V \ V) \ {(0 : E)}
    let u := diskLabel w v
    A.Nonempty ∧ sInf (u '' A) ≤ u p ∧ u p ≤ sSup (u '' A) := by
  have hc := comparison_cylinder_closed hcy
  have hr (x) (hx : x ∈ closure V) : ‖x‖ ≤ 2 :=
    comparison_cylinder_size hw (hc _ hx).1 (hc _ hx).2
  have hk : IsCompact (closure V) :=
    (isCompact_closedBall (0 : E) 2).of_isClosed_subset isClosed_closure
      (fun x hx => mem_closedBall_zero_iff.mpr (hr x hx))
  let W := fun t => graphHeight w (v t)
  have hc' : ContinuousOn (fun q : ℝ × E => W q.1 q.2) (I ×ˢ closure V) := by
    have hc'' : Continuous (fun q : ℝ × E => (q.1, diskBase w q.2)) :=
      continuous_fst.prodMk ((diskBase_continuous w).comp continuous_snd)
    have hmap : MapsTo (fun q : ℝ × E => (q.1, diskBase w q.2)) (I ×ˢ closure V)
        (I ×ˢ {y : E | ⟪w, y⟫ = 0 ∧ ‖y‖ ≤ 1}) :=
      fun q hq => ⟨hq.1, diskBase_orthogonal hw q.2, (hc _ hq.2).1⟩
    exact ((innerSL ℝ w).continuous.comp continuous_snd).continuousOn.sub
      (hv.1.comp hc''.continuousOn hmap)
  have hd (t) (ht : t ∈ J) : ContDiffAt ℝ 1 (W t) 0 :=
    (comparison_leaf_control hw hv ht (x := 0)
      (by simp [diskBase])).1.of_le (by norm_num)
  have hm (x) (hx : x ∈ closure V) (t) (ht : t ∈ J) :
      deriv (fun s => W s x) t ≤ -(1 / 2) := by
    have hu := hv.2.2.1 t ht _ (diskBase_orthogonal hw x) (hc _ hx).1
    change deriv (fun s => ⟪w, x⟫ - v s (diskBase w x)) t ≤ _
    rw [deriv_const_sub]
    exact neg_le_neg hu
  have hu (x) (hx : x ∈ closure V) :
      diskLabel w v x ∈ J ∧ W (diskLabel w v x) x = 0 := by
    obtain ⟨h, h', _⟩ := diskLabel_spec hw hv (hc _ hx).1 (hc _ hx).2
    exact ⟨h, h'⟩
  have he (x) (hx : x ∈ closure V) : W 1 x < 0 ∧ 0 < W (-1) x := by
    have h := comparison_endpoints hw hv (hc _ hx).1 (hc _ hx).2
    exact ⟨sub_neg.mpr h.2, sub_pos.mpr h.1⟩
  exact sliding_maximum_on_closure hk hx hr (by norm_num) hτ hτ' hc' hd hm hu he htest p hp

/-- The nonzero boundary of a bounded piece belongs to the rescaled
surface by the relative closedness in the original punctured ball. -/
theorem comparison_relative_boundary
    (hs : proper_in S P₀) (hpos : 0 < h) (hh : h ≤ 1 / 6)
    (hw : ‖w‖ = 1) (hV : ∀ x ∈ V, h • x ∈ S)
    (hcy : ∀ x ∈ V, ‖diskBase w x‖ < 1 ∧ |⟪w, x⟫| ≤ 1 / 2) :
    (closure V \ V) \ {(0 : E)} =
      (closure V ∩ ((fun y : E => h • y) ⁻¹' S)) \ V := by
  ext x
  constructor
  · rintro ⟨⟨hx, hx'⟩, hx₀⟩
    have hc := comparison_cylinder_closed hcy x hx
    have hb : h • x ∈ B := by
      rw [mem_ball_zero_iff, norm_smul_of_nonneg hpos.le]
      exact (mul_le_mul hh (comparison_cylinder_size hw hc.1 hc.2)
        (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)
    have hmap : MapsTo (fun y : E => h • y) V S := hV
    have hcl := hmap.closure (continuous_id.const_smul h)
    exact ⟨⟨hx, hs.2 ⟨hcl hx, hb, smul_ne_zero hpos.ne' (show x ≠ 0 from hx₀)⟩⟩, hx'⟩
  · rintro ⟨⟨hx, hx'⟩, hx₀⟩
    refine ⟨⟨hx, hx₀⟩, ?_⟩
    rintro (rfl : x = 0)
    exact (hs.1 hx').2 (smul_zero h)

private theorem comparison_one_leaf (hw : ‖w‖ = 1) (hv : comparisonDisks G w v d)
    (hcy : ∀ x ∈ V, ‖diskBase w x‖ < 1 ∧ |⟪w, x⟫| ≤ 1 / 2)
    (hmax : ∀ p ∈ closure V,
      let A := (closure V \ V) \ {(0 : E)}
      let u := diskLabel w v
      A.Nonempty ∧ sInf (u '' A) ≤ u p ∧ u p ≤ sSup (u '' A))
    (ht : t ∈ I)
    (hb : ∀ x ∈ (closure V \ V) \ {(0 : E)}, graphHeight w (v t) x = 0) :
    ∀ x ∈ closure V, graphHeight w (v t) x = 0 := by
  let A := (closure V \ V) \ {(0 : E)}
  let u := diskLabel w v
  have he (x) (hx : x ∈ closure V) : graphHeight w (v t) x = 0 ↔ u x = t :=
    (diskLabel_spec hw hv (comparison_cylinder_closed hcy _ hx).1
      (comparison_cylinder_closed hcy _ hx).2).2.2 _ ht
  intro p hp
  obtain ⟨⟨x, hx⟩, hl, hu⟩ := hmax p hp
  have him : u '' A = {t} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (he y hy.1.1).mp (hb _ hy)
    · rintro (rfl : z = t)
      exact ⟨x, hx, (he x hx.1.1).mp (hb _ hx)⟩
  change sInf (u '' A) ≤ u p at hl
  change u p ≤ sSup (u '' A) at hu
  rw [him, csInf_singleton] at hl
  rw [him, csSup_singleton] at hu
  exact (he _ hp).mpr (le_antisymm hu hl)

/-- For an open subset in the surface topology, its frontier in the
surface is the ambient closure intersected with the surface minus the piece. -/
theorem surface_frontier_of_open {T : Set E} {W : Set T} (ho : IsOpen W) :
    (Subtype.val '' frontier W : Set E) =
      (closure (Subtype.val '' W) ∩ T) \ (Subtype.val '' W) := by
  rw [frontier, ho.interior_eq]
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨⟨closure_subtype.mp hy, y.property⟩, fun ⟨z, hz, he⟩ =>
      hy' ((Subtype.ext he : z = y) ▸ hz)⟩
  · rintro ⟨⟨hx, hx'⟩, hx''⟩
    exact ⟨⟨x, hx'⟩, ⟨closure_subtype.mpr hx, fun h => hx'' ⟨⟨x, hx'⟩, h, rfl⟩⟩, rfl⟩

/-- The sliding comparison on a relatively open piece of the dilated
stationary surface. The inequalities include p = 0 whenever the closure
contains the puncture. If the boundary lies on one leaf the entire closure
lies on that leaf. No connectedness of the piece is needed. -/
theorem slide_comparison_disks
    (hl : 0 < l) (hb : ∀ y ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G y n)
    (hh : ∀ y ∈ B, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z))
    (hm : 0 < m)
    (hell : ∀ y ∈ B, ∀ n : E, ‖n‖ = 1 → ∀ v, ⟪n, v⟫ = 0 →
      m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) n v v) :
    ∃ d h₀ : ℝ, 0 < d ∧ 0 < h₀ ∧
    ∀ {S : Set E} {h : ℝ} {w : E} {v : ℝ → E → ℝ},
      proper_in S P₀ → embedded_surface S → stationary (N := E) G S P₀ →
      0 < h → h ≤ h₀ → ‖w‖ = 1 → comparisonDisks (fun y => G (h • y)) w v d →
      let T := (fun x : E => h • x) ⁻¹' S
      ∀ V : Set T, IsOpen V →
        (∀ x ∈ V, ‖diskBase w x‖ < 1 ∧ |⟪w, (x : E)⟫| ≤ 1 / 2) →
        let K := closure (Subtype.val '' V)
        let A := Subtype.val '' frontier V
        let u := diskLabel w v
        (∀ p ∈ K, A.Nonempty ∧ sInf (u '' A) ≤ u p ∧ u p ≤ sSup (u '' A)) ∧
        (∀ t ∈ I, (∀ x ∈ A, graphHeight w (v t) x = 0) →
          ∀ x ∈ K, graphHeight w (v t) x = 0) ∧
        ∀ t, (∀ x ∈ A, u x = t) →
          ∀ x ∈ K, u x = t ∧ graphHeight w (v t) x = 0 := by
  obtain ⟨τ, d, h₀, hτ, hτ', hd, hh₀, hh₀', hcontact⟩ :=
    exists_stationary_contact_exclusion hl hb hh hg hm hell
  refine ⟨d, h₀, hd, hh₀, ?_⟩
  intro S h w v hp hs hstat hpos hsmall hw hv T V ho hcy K A u
  let U := (Subtype.val '' V : Set E)
  have hU (x) (hx : x ∈ U) : h • x ∈ S := by
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  have hx (x) (h : x ∈ U) : x ≠ 0 := by
    rintro rfl
    exact (hp.1 (hU _ h)).2 (smul_zero _)
  have hcy' (x) (hx : x ∈ U) : ‖diskBase w x‖ < 1 ∧ |⟪w, x⟫| ≤ 1 / 2 := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact hcy y hy
  have hA : A = (closure U \ U) \ {(0 : E)} :=
    (surface_frontier_of_open ho).trans
      (comparison_relative_boundary hp hpos (hsmall.trans hh₀') hw hU hcy').symm
  have htest (t) (ht : t ∈ J) (x) (hx' : x ∈ U) (D : E → ℝ)
      (hD : D = graphHeight w (v t) ∨ D = -graphHeight w (v t))
      (ε : ℝ) (hε : 0 < ε) (hz : D x + ε * (‖x‖ / 2) ^ τ = 0) :
      ¬IsMaxOn (fun y => D y + ε * (‖y‖ / 2) ^ τ) (closure U) x := by
    obtain ⟨hy, hz'⟩ := hcy' x hx'
    obtain ⟨a, ha, ht', hc, h₁, h₂, hp', he⟩ :=
      comparison_signed_control hh hg hpos (hsmall.trans hh₀') hw hv ht hy hD
    intro hmax
    apply hcontact hs hstat hpos hsmall (hx _ hx') (hU _ hx')
      (comparison_cylinder_size hw hy.le hz') ha ht' hc h₁ h₂ hp' he hε hz
    obtain ⟨y, hy', rfl⟩ := hx'
    have hmem : U ∈ 𝓝[T] (y : E) := by
      rw [← map_nhds_subtype_val]
      exact image_mem_map (ho.mem_nhds hy')
    exact eventually_of_mem hmem fun z hz => hmax (subset_closure hz)
  have hmax := comparison_label_bounds hw hv hx hcy' hτ hτ' htest
  rw [hA]
  refine ⟨hmax, fun _ ht h => comparison_one_leaf hw hv hcy' hmax ht h, ?_⟩
  intro t ht x hx'
  have hu (z) (hz : z ∈ closure U) :=
    diskLabel_spec hw hv (comparison_cylinder_closed hcy' z hz).1
      (comparison_cylinder_closed hcy' z hz).2
  obtain ⟨y, hy⟩ := (hmax _ hx').1
  have ht' : t ∈ I := ht y hy ▸ Ioo_subset_Icc_self (hu _ hy.1.1).1
  have he := comparison_one_leaf hw hv hcy' hmax ht'
    (fun z hz => ((hu _ hz.1.1).2.2 _ ht').mpr (ht z hz)) _ hx'
  exact ⟨((hu _ hx').2.2 _ ht').mp he, he⟩

end RemovableSingularityLean.RemovalCriteria
