/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideDisksFill
public import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exclusion of other sheets by the same comparison disks

§3. Once one end fills the zero disk, any remaining points
in a smaller ball lie on one of its two sides. Take the whole open piece
on each side and apply the sliding comparison again. Its relative boundary
lies on the outer sphere and the labels there form a compact set of strict
sign. The puncture therefore cannot lie in its closure. This argument
does not require a separate ordering of the tangent planes of two ends.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set InnerProductSpace
open scoped RealInnerProductSpace Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "B" => ball (0 : E) 1
local notation "P₀" => B \ {(0 : E)}
local notation "C" => closedBall (0 : E) (1 / 4)
local notation "O" => ball (0 : E) (1 / 4)
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

variable {S T V A : Set E} {x y w : E} {G : E → E → ℝ}
variable {v : ℝ → E → ℝ} {l m h d : ℝ}

private theorem inner_ball_cylinder (hw : ‖w‖ = 1) (hx : x ∈ C) :
    ‖diskBase w x‖ < 1 ∧ |⟪w, x⟫| ≤ 1 / 2 := by
  have hx' := mem_closedBall_zero_iff.mp hx
  have hz := abs_real_inner_le_norm w x
  rw [hw, one_mul] at hz
  refine ⟨?_, by linarith only [hz, hx']⟩
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_smul, hw, mul_one, Real.norm_eq_abs]
  linarith only [hz, hx']

private theorem comparison_continuousOn (hw : ‖w‖ = 1) (hv : comparisonDisks G w v d) :
    ContinuousOn (fun q : ℝ × E => graphHeight w (v q.1) q.2) (I ×ˢ C) := by
  have hc : Continuous (fun q : ℝ × E => (q.1, diskBase w q.2)) :=
    continuous_fst.prodMk ((diskBase_continuous w).comp continuous_snd)
  have hmap : MapsTo (fun q : ℝ × E => (q.1, diskBase w q.2)) (I ×ˢ C)
      (I ×ˢ {y : E | ⟪w, y⟫ = 0 ∧ ‖y‖ ≤ 1}) :=
    fun q hq => ⟨hq.1, diskBase_orthogonal hw q.2, (inner_ball_cylinder hw hq.2).1.le⟩
  exact ((innerSL ℝ w).continuous.comp continuous_snd).continuousOn.sub
    (hv.1.comp hc.continuousOn hmap)

/-- Compact sets in the smaller ball have compact sets of labels. It
suffices to project the closed graph of the parameter relation. -/
theorem isCompact_diskLabel_image (hw : ‖w‖ = 1) (hv : comparisonDisks G w v d)
    (hk : IsCompact A) (ha : A ⊆ C) : IsCompact (diskLabel w v '' A) := by
  let F := fun q : ℝ × E => graphHeight w (v q.1) q.2
  have hc : ContinuousOn F (I ×ˢ A) :=
    (comparison_continuousOn hw hv).mono (prod_mono Subset.rfl ha)
  have hk' : IsCompact (F ⁻¹' {(0 : ℝ)} ∩ (I ×ˢ A)) := by
    obtain ⟨K, hK, he⟩ := continuousOn_iff_isClosed.mp hc _
      (show IsClosed {(0 : ℝ)} from isClosed_singleton)
    rw [he]
    exact (isCompact_Icc.prod hk).inter_left hK
  have he : Prod.fst '' (F ⁻¹' {(0 : ℝ)} ∩ (I ×ˢ A)) = diskLabel w v '' A := by
    ext t
    constructor
    · rintro ⟨⟨t, x⟩, ⟨hz, ht, hx⟩, rfl⟩
      obtain ⟨hy, hy'⟩ := inner_ball_cylinder hw (ha hx)
      exact ⟨x, hx, ((diskLabel_spec hw hv hy.le hy').2.2 _ ht).mp hz⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hy, hy'⟩ := inner_ball_cylinder hw (ha hx)
      obtain ⟨hm, hz, _⟩ := diskLabel_spec hw hv hy.le hy'
      exact ⟨(_, x), ⟨hz, Ioo_subset_Icc_self hm, hx⟩, rfl⟩
  rw [← he]
  exact hk'.image continuous_fst

private theorem diskLabel_same_sign (hw : ‖w‖ = 1) (hv : comparisonDisks G w v d)
    (hx : x ∈ C) (a : ℝ) :
    0 < a * graphHeight w (v 0) x ↔ 0 < a * diskLabel w v x := by
  obtain ⟨hy, hz⟩ := inner_ball_cylinder hw hx
  obtain ⟨hu, he, _⟩ := diskLabel_spec hw hv hy.le hz
  have ht := diskBase_orthogonal hw x
  have hc : ContinuousOn (fun s => v s (diskBase w x)) I :=
    hv.1.comp (continuous_id.prodMk (continuous_const (y := diskBase w x))).continuousOn
      (fun _ hs => ⟨hs, ht, hy.le⟩)
  have hm := strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (by
    rw [interior_Icc]
    exact fun s hs => (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hv.2.2.1 s hs _ ht hy.le))
  have h₀ : (0 : ℝ) ∈ I := by constructor <;> norm_num
  have hu' := Ioo_subset_Icc_self hu
  have he' : graphHeight w (v 0) x = v (diskLabel w v x) (diskBase w x) - v 0 (diskBase w x) :=
    congrArg (· - v 0 (diskBase w x)) (sub_eq_zero.mp he)
  rw [he', mul_pos_iff, mul_pos_iff, sub_pos, sub_neg, hm.lt_iff_lt h₀ hu', hm.lt_iff_lt hu' h₀]

private theorem label_contradiction {a : ℝ} {Y : Set ℝ}
    (hk : IsCompact Y) (hne : Y.Nonempty) (hl : sInf Y ≤ 0) (hu : 0 ≤ sSup Y)
    (hstrict : ∀ t ∈ Y, 0 < a * t) : False := by
  rcases le_total 0 a with ha | ha
  · exact (hstrict _ (hk.sInf_mem hne)).not_ge (mul_nonpos_of_nonneg_of_nonpos ha hl)
  · exact (hstrict _ (hk.sSup_mem hne)).not_ge (mul_nonpos_of_nonpos_of_nonneg ha hu)

private theorem on_side_open {a : ℝ} {D : E → ℝ}
    (hd : ∀ x ∈ C, ContinuousAt D x) :
    IsOpen {x : T | (x : E) ∈ O ∧ 0 < a * D x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have h : ContinuousAt (fun y : T => a * D y) x :=
    continuousAt_const.mul ((hd _ (ball_subset_closedBall hx.1)).comp
      continuous_subtype_val.continuousAt)
  exact inter_mem (continuous_subtype_val.continuousAt.eventually (isOpen_ball.mem_nhds hx.1))
    (h.eventually_const_lt hx.2)

private theorem side_frontier {U : Set T} {a : ℝ} {D : E → ℝ}
    (ha : a ≠ 0) (hd : ∀ x ∈ C, ContinuousAt D x)
    (ho : IsOpen U) (hu : ∀ x : T, (x : E) ∈ C → (D x = 0 ↔ x ∈ U))
    (hU : ∀ x ∈ U, D x = 0) :
    let W := {x : T | (x : E) ∈ O ∧ 0 < a * D x}
    ∀ x ∈ frontier W, (x : E) ∈ sphere (0 : E) (1 / 4) ∧ 0 < a * D x := by
  intro W x hx
  have hw : IsOpen W := on_side_open hd
  rw [frontier, hw.interior_eq] at hx
  have hcl : (x : E) ∈ closure (Subtype.val '' W) := closure_subtype.mp hx.1
  have hC : (x : E) ∈ C := by
    refine closure_minimal ?_ isClosed_closedBall hcl
    rintro _ ⟨y, hy, rfl⟩
    exact ball_subset_closedBall hy.1
  have hne : D x ≠ 0 := by
    intro hz
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hx.1 U (ho.mem_nhds ((hu x hC).mp hz))
    have hpos : 0 < a * D y := hy'.2
    rw [hU _ hy, mul_zero] at hpos
    exact hpos.false
  have hpos : 0 < a * D x := by
    refine lt_of_le_of_ne (le_of_not_gt ?_) (mul_ne_zero ha hne).symm
    intro hneg
    have hc : ContinuousAt (fun y : E => a * D y) x := continuousAt_const.mul (hd _ hC)
    obtain ⟨_, hy, y, hy', rfl⟩ :=
      mem_closure_iff_nhds.mp hcl _ (hc.eventually_lt_const hneg)
    exact hy'.2.not_ge hy.le
  refine ⟨mem_sphere.mpr (le_antisymm (mem_closedBall.mp hC) ?_), hpos⟩
  exact le_of_not_gt fun h => hx.2 ⟨mem_ball.mpr h, hpos⟩

private theorem no_side_accumulation {U : Set T}
    (hw : ‖w‖ = 1) (hv : comparisonDisks G w v d)
    (hu₀ : diskLabel w v 0 = 0)
    (ho : IsOpen U) (hU : Subtype.val '' U = puncturedDisk w (v 0))
    (hT : ∀ x ∈ T, x ≠ 0)
    (hmax : ∀ W : Set T, IsOpen W → (∀ x ∈ W, (x : E) ∈ O) →
      (0 : E) ∈ closure (Subtype.val '' W) →
      let A := Subtype.val '' frontier W
      let u := diskLabel w v
      A = (closure (Subtype.val '' W) \ (Subtype.val '' W)) \ {(0 : E)} ∧
        A.Nonempty ∧ sInf (u '' A) ≤ u 0 ∧ u 0 ≤ sSup (u '' A))
    {a : ℝ} (ha : a ≠ 0) :
    (0 : E) ∉ closure (Subtype.val ''
      {x : T | (x : E) ∈ O ∧ 0 < a * graphHeight w (v 0) x}) := by
  let D := graphHeight w (v 0)
  let W := {x : T | (x : E) ∈ O ∧ 0 < a * D x}
  let A := (Subtype.val '' frontier W : Set E)
  have hd (x) (hx : x ∈ C) : ContinuousAt D x := by
    obtain ⟨hc, h₁, h₂, _⟩ := hv.2.2.2 0 (by constructor <;> norm_num) _
      (diskBase_orthogonal hw x) (inner_ball_cylinder hw hx).1
    exact (graphHeight_jet_bounds hw (x := x) hc h₁ h₂).1.continuousAt
  have he (x : T) (hx : x ∈ U) : D x = 0 :=
    (hU.subset (mem_image_of_mem Subtype.val hx)).1
  have hu (x : T) (hx : (x : E) ∈ C) : D x = 0 ↔ x ∈ U := by
    refine ⟨fun hz => ?_, he x⟩
    obtain ⟨y, hy, hy'⟩ := hU.symm.subset (show (x : E) ∈ puncturedDisk w (v 0) from
      ⟨hz, (inner_ball_cylinder hw hx).1, hT _ x.property⟩)
    exact (Subtype.ext hy' : y = x) ▸ hy
  intro hz
  obtain ⟨hA, hne, hl, hr⟩ := hmax W (on_side_open hd) (fun _ hx => hx.1) hz
  rw [hu₀] at hl hr
  have hf (x) (hx : x ∈ A) :
      x ∈ sphere (0 : E) (1 / 4) ∧ 0 < a * D x := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact side_frontier ha hd ho hu he y hy
  have hk : IsCompact A := by
    have heq : A = closure (Subtype.val '' W) ∩ sphere (0 : E) (1 / 4) := by
      refine Subset.antisymm (fun x hx => ⟨(hA.subset hx).1.1, (hf _ hx).1⟩) ?_
      rintro x ⟨hx, hx'⟩
      refine hA.symm.subset ⟨⟨hx, ?_⟩, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact (mem_ball.mp hy.1).ne (mem_sphere.mp hx')
      · rintro (rfl : x = 0)
        simp at hx'
    rw [heq]
    exact (isCompact_sphere _ _).inter_left isClosed_closure
  have hsub : A ⊆ C := fun x hx => sphere_subset_closedBall (hf x hx).1
  apply label_contradiction (a := a) (isCompact_diskLabel_image hw hv hk hsub)
    (hne.image _) hl hr
  rintro _ ⟨x, hx, rfl⟩
  exact (diskLabel_same_sign hw hv (hsub hx) a).mp (hf x hx).2

private theorem no_other_sheet {U : Set T}
    (hw : ‖w‖ = 1) (hv : comparisonDisks G w v d)
    (hu₀ : diskLabel w v 0 = 0)
    (ho : IsOpen U) (hU : Subtype.val '' U = puncturedDisk w (v 0))
    (hT : ∀ x ∈ T, x ≠ 0)
    (hmax : ∀ W : Set T, IsOpen W → (∀ x ∈ W, (x : E) ∈ O) →
      (0 : E) ∈ closure (Subtype.val '' W) →
      let A := Subtype.val '' frontier W
      let u := diskLabel w v
      A = (closure (Subtype.val '' W) \ (Subtype.val '' W)) \ {(0 : E)} ∧
        A.Nonempty ∧ sInf (u '' A) ≤ u 0 ∧ u 0 ≤ sSup (u '' A)) :
    T =ᶠ[𝓝 (0 : E)] Subtype.val '' U := by
  have hp := no_side_accumulation hw hv hu₀ ho hU hT hmax (a := 1) one_ne_zero
  have hn := no_side_accumulation hw hv hu₀ ho hU hT hmax (a := -1) (by norm_num)
  refine eventuallyEqSet_iff.mpr ?_
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp,
    isClosed_closure.isOpen_compl.mem_nhds hn,
    ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 4)] with x hupper hlower hx
  constructor
  · intro hxT
    have hz : graphHeight w (v 0) x = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlower (subset_closure ⟨⟨x, hxT⟩, ⟨hx, by simpa only [neg_one_mul, neg_pos] using h⟩,
          rfl⟩)
      · exact hupper (subset_closure ⟨⟨x, hxT⟩, ⟨hx, by simpa only [one_mul] using h⟩, rfl⟩)
    exact hU.symm.subset ⟨hz, (inner_ball_cylinder hw (ball_subset_closedBall hx)).1, hT _ hxT⟩
  · rintro ⟨y, _, rfl⟩
    exact y.property

private theorem scale_piece_extension {h : ℝ} (hh : 0 < h) (hs : embedded_surface S)
    (he : (fun y : E => h • y) ⁻¹' S =ᶠ[𝓝 (0 : E)] V)
    (hv : embedded_surface (insert 0 ((fun y : E => h • y) '' V))) :
    S =ᶠ[𝓝 (0 : E)] (fun y : E => h • y) '' V ∧ embedded_surface (insert 0 S) := by
  have ht : Tendsto (fun y : E => h⁻¹ • y) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using
      (show Continuous (fun y : E => h⁻¹ • y) from continuous_id.const_smul h⁻¹).tendsto 0
  have he' : S =ᶠ[𝓝 (0 : E)] (fun y : E => h • y) '' V := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [ht.eventually he.mem_iff] with y hy
    change h • h⁻¹ • y ∈ S ↔ h⁻¹ • y ∈ V at hy
    rw [smul_inv_smul₀ hh.ne'] at hy
    refine ⟨fun hs => ⟨_, hy.mp hs, smul_inv_smul₀ hh.ne' y⟩, fun ⟨x, hx, hx'⟩ => hy.mpr ?_⟩
    rw [← hx', inv_smul_smul₀ hh.ne']
    exact hx
  obtain ⟨f, hf⟩ := hv _ (mem_insert _ _)
  refine ⟨he', hs.insert_iff.mpr ⟨f, hf.congr (eventuallyEqSet_iff.mpr ?_)⟩⟩
  filter_upwards [he'.mem_iff] with y hy
  exact or_congr_right hy.symm

/-- One inner piece with the indicated outer boundary suffices for
embedded removal. Every point of S sufficiently close to zero lies on the
completed zero disk. No number of ends or separation of ends is assumed. -/
theorem embedded_extension_of_one_comparison_piece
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
      ∀ U : Set T, IsOpen U →
        (∀ x ∈ U, ‖diskBase w x‖ < 1 ∧ |⟪w, (x : E)⟫| ≤ 1 / 2) →
        (0 : E) ∈ closure (Subtype.val '' U) →
        (∀ x ∈ frontier U, ‖diskBase w x‖ = 1 ∧ graphHeight w (v 0) x = 0) →
        v 0 0 = 0 ∧ S =ᶠ[𝓝 (0 : E)] (fun x : E => h • x) '' puncturedDisk w (v 0) ∧
          embedded_surface (insert 0 S) := by
  obtain ⟨d₁, h₁, hd₁, hh₁, hfill⟩ := slide_fills_zero_disk hl hb hh hg hm hell
  obtain ⟨d₂, h₂, hd₂, hh₂, hslide⟩ := slide_comparison_disks hl hb hh hg hm hell
  refine ⟨min d₁ d₂, min (min h₁ h₂) (1 / 6), by positivity, by positivity, ?_⟩
  intro S h w v hp hs hstat hpos hsmall hw hv T U ho hcy hz hbdy
  have hh' := hsmall.trans (min_le_left _ _)
  obtain ⟨hu₀, hv₀, he, hemb⟩ := hfill hp hs hstat hpos (hh'.trans (min_le_left _ _))
    hw (hv.mono (min_le_left _ _)) U ho hcy hz hbdy
  have hT (x) (hx : x ∈ T) : x ≠ 0 := by
    rintro rfl
    exact (hp.1 hx).2 (smul_zero _)
  have heq : T =ᶠ[𝓝 (0 : E)] Subtype.val '' U := by
    refine no_other_sheet hw hv hu₀ ho he hT ?_
    intro W hW hball h₀ A u
    have hc (x) (hx : x ∈ W) := inner_ball_cylinder hw (ball_subset_closedBall (hball x hx))
    have hj := hslide hp hs hstat hpos (hh'.trans (min_le_right _ _)) hw
      (hv.mono (min_le_right _ _)) W hW hc
    refine ⟨(surface_frontier_of_open hW).trans ?_, hj.1 _ h₀⟩
    symm
    refine comparison_relative_boundary hp hpos (hsmall.trans (min_le_right _ _)) hw ?_ ?_
    · rintro _ ⟨x, _, rfl⟩
      exact x.property
    · rintro _ ⟨x, hx, rfl⟩
      exact hc _ hx
  have hj := scale_piece_extension hpos hs heq hemb
  rw [he] at hj
  exact ⟨hv₀, hj⟩

end RemovableSingularityLean.RemovalCriteria
